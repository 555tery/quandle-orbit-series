#!/usr/bin/env python3
"""Build a generated proof DAG using ordinary Lean, in dependency order.

Independent modules can compile concurrently. Every merge is compiled
only after all imported proof modules have been checked successfully.
External modules are supplied by lake env. This does not use native_decide.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import json
import hashlib
import shutil
import tempfile
import os
from pathlib import Path
import re
import subprocess
import time

def main():
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--registry',type=Path,help='content-addressed cache of checked modules')
    p.add_argument('--environment-key',help='hash of pinned Lean toolchain, actual lake manifest and verifier sources')
    a=p.parse_args()
    if a.registry:
        assert a.environment_key and re.fullmatch(r'[0-9a-f]{64}',a.environment_key)
        a.registry=a.registry.resolve();a.registry.mkdir(parents=True,exist_ok=True)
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
    keys={}
    legacy_keys={}
    # The first successful registry build used this exact checker.
    # The later changes only add progress logging and cache migration.
    legacy_checker='c855ee1ac78a5b68847d303e1de55a891531d2c3ea5d14c91a806ba31c0dccd9'
    def digest(path):
        with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
    def module_key(name,memo,checker):
        if name not in memo:
            material={'environment':a.environment_key,'checker':checker,
                'name':name,'source':digest(root/(name+'.lean')),
                'imports':{d:module_key(d,memo,checker) for d in sorted(deps[name])}}
            memo[name]=hashlib.sha256(json.dumps(material,sort_keys=True).encode()).hexdigest()
        return memo[name]
    if a.registry:
        # Precompute keys in dependency order; source hashes transitively
        # cover all generated modules. Cache is only a build optimization.
        current_checker=digest(Path(__file__))
        for name in names:
            module_key(name,keys,current_checker)
            module_key(name,legacy_keys,legacy_checker)
    env=dict(os.environ)
    env['LEAN_PATH']=str(root)+os.pathsep+env.get('LEAN_PATH','')
    forbidden=re.compile(r'\b(?:sorryAx|ofReduceBool|native_decide)\b')
    allowed={'propext','Classical.choice','Quot.sound'}
    def audit(output,name):
        if forbidden.search(output):raise RuntimeError(name+' forbidden axiom')
        audits=re.findall(r'depends on axioms: \[([^\]]*)\]',output)
        for row in audits:
            actual={x.strip() for x in row.split(',') if x.strip()}
            if actual-allowed:raise RuntimeError(name+' unexpected axioms: '+str(actual-allowed))
        return len(audits)
    def build(name):
        start=time.monotonic()
        log=root/(name+'.log')
        olean=root/(name+'.olean')
        key=keys.get(name)
        entry=a.registry/key if a.registry else None
        def publish(audits):
            if not entry or entry.exists():return
            tmp=Path(tempfile.mkdtemp(prefix=key+'.',dir=a.registry))
            shutil.copy2(olean,tmp/'module.olean');shutil.copy2(log,tmp/'module.log')
            record={'key':key,'module':name,'source_sha256':digest(root/(name+'.lean')),
                'olean_sha256':digest(tmp/'module.olean'),'log_sha256':digest(tmp/'module.log'),
                'audits':audits}
            (tmp/'record.json').write_text(json.dumps(record,sort_keys=True)+'\n')
            try:tmp.rename(entry)
            except FileExistsError:shutil.rmtree(tmp)
        if entry:
            candidates=[entry,a.registry/legacy_keys[name]]
            for candidate in candidates:
                if not candidate.is_dir():continue
                try:
                    record=json.loads((candidate/'record.json').read_text())
                    assert record['key']==candidate.name and record['module']==name
                    assert record['source_sha256']==digest(root/(name+'.lean'))
                    assert record['olean_sha256']==digest(candidate/'module.olean')
                    assert record['log_sha256']==digest(candidate/'module.log')
                    audits=audit((candidate/'module.log').read_text(),name)
                    assert audits==record['audits']
                    shutil.copy2(candidate/'module.olean',olean)
                    shutil.copy2(candidate/'module.log',log)
                    publish(audits)
                    print('Reused',name,key,'from',candidate.name,flush=True)
                    return {'module':name,'seconds':round(time.monotonic()-start,3),'audits':audits,'reused':True,'key':key}
                except (OSError,ValueError,KeyError,AssertionError,RuntimeError) as exc:
                    print('Discard invalid cache entry',name,str(exc),flush=True)
                    shutil.rmtree(candidate)
        with log.open('w') as f:
            r=subprocess.run(['/usr/bin/time','-f','kernel check wall=%e sec maxrss=%M KiB',
                'lean','--root='+str(root),'-o',str(root/(name+'.olean')),
                str(root/(name+'.lean'))],stdout=f,stderr=subprocess.STDOUT,env=env)
        output=log.read_text()
        if r.returncode:raise RuntimeError(name+' failed:\n'+output[-12000:])
        audits=audit(output,name)
        for line in output.splitlines():
            if 'kernel check wall=' in line or 'depends on axioms:' in line:
                print(name,line,flush=True)
        assert (root/(name+'.olean')).is_file()
        publish(audits)
        return {'module':name,'seconds':round(time.monotonic()-start,3),'audits':audits,'reused':False,'key':key}
    pending=set(names);finished=set();running={};results=[]
    started=time.monotonic()
    def write_progress(complete):
        # Persist a ledger after each successful module, even if a later
        # module fails. It is not a proof of the whole shard.
        p=root/'progress.json'
        tmp=p.with_suffix('.tmp')
        tmp.write_text(json.dumps({'environment_key':a.environment_key,
            'complete':complete,'modules':results,'expected_modules':len(names),
            'reused':sum(r['reused'] for r in results),
            'elapsed':round(time.monotonic()-started,3)},indent=2)+'\n')
        tmp.replace(p)
    write_progress(False)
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
                write_progress(False)
                print('Checked',name,len(finished),'/',len(names),flush=True)
    assert finished==expected
    write_progress(True)
    (root/'verification.json').write_text(json.dumps({'modules':results,
        'jobs':a.jobs,'environment_key':a.environment_key,'reused':sum(r['reused'] for r in results),
        'elapsed':round(time.monotonic()-started,3)},indent=2)+'\n')
    print('All generated modules checked:',len(finished),flush=True)
if __name__=='__main__':
    main()
