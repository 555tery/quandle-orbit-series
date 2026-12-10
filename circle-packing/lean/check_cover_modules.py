#!/usr/bin/env python3
"""Build a generated proof DAG using ordinary Lean, in dependency order.

Independent modules can compile concurrently. Every merge is compiled
only after all imported proof modules have been checked successfully.
External modules are supplied by lake env. This does not use native_decide.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import json
import os
from pathlib import Path
import re
import subprocess
import time

def main():
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path)
    p.add_argument('--jobs',type=int,default=2)
    a=p.parse_args()
    root=a.directory.resolve()
    names=(root/'build-order.txt').read_text().splitlines()
    assert names and len(names)==len(set(names)) and a.jobs>0
    expected=set(names)
    deps={}
    for name in names:
        assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',name)
        src=(root/(name+'.lean')).read_text()
        assert not re.search(r'\b(?:native_decide|sorry|admit)\b',src)
        imports=re.findall(r'^import\s+(\S+)',src,re.M)
        deps[name]=set(imports)&expected
        # Rebuild even if stale output was left by a failed invocation.
        (root/(name+'.olean')).unlink(missing_ok=True)
    env=dict(os.environ)
    env['LEAN_PATH']=str(root)+os.pathsep+env.get('LEAN_PATH','')
    forbidden=re.compile(r'\b(?:sorryAx|ofReduceBool|native_decide)\b')
    allowed={'propext','Classical.choice','Quot.sound'}
    def build(name):
        start=time.monotonic()
        log=root/(name+'.log')
        with log.open('w') as f:
            r=subprocess.run(['/usr/bin/time','-f','kernel check wall=%e sec maxrss=%M KiB',
                'lean','--root='+str(root),'-o',str(root/(name+'.olean')),
                str(root/(name+'.lean'))],stdout=f,stderr=subprocess.STDOUT,env=env)
        output=log.read_text()
        if r.returncode or forbidden.search(output):
            raise RuntimeError(name+' failed:\n'+output[-12000:])
        audits=re.findall(r'depends on axioms: \[([^\]]*)\]',output)
        for row in audits:
            actual={x.strip() for x in row.split(',') if x.strip()}
            if actual-allowed:
                raise RuntimeError(name+' unexpected axioms: '+str(actual-allowed))
        for line in output.splitlines():
            if 'kernel check wall=' in line or 'depends on axioms:' in line:
                print(name,line,flush=True)
        assert (root/(name+'.olean')).is_file()
        return {'module':name,'seconds':round(time.monotonic()-start,3),'audits':len(audits)}
    pending=set(names);finished=set();running={};results=[]
    started=time.monotonic()
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        while pending or running:
            ready=[name for name in names if name in pending and deps[name]<=finished]
            for name in ready[:max(0,a.jobs-len(running))]:
                pending.remove(name)
                running[pool.submit(build,name)]=name
                print('Checking',name,flush=True)
            if not running:
                raise RuntimeError('cyclic module dependencies: '+str(sorted(pending)))
            done,_=wait(running,return_when=FIRST_COMPLETED)
            for f in done:
                name=running.pop(f)
                results.append(f.result())
                finished.add(name)
                print('Checked',name,len(finished),'/',len(names),flush=True)
    assert finished==expected
    (root/'verification.json').write_text(json.dumps({'modules':results,
        'jobs':a.jobs,'elapsed':round(time.monotonic()-started,3)},indent=2)+'\n')
    print('All generated modules checked:',len(finished),flush=True)
if __name__=='__main__':
    main()
