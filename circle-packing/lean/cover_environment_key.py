#!/usr/bin/env python3
"""Fingerprint the actual resolved Lean build environment, not a moving branch."""
import hashlib
from pathlib import Path
import platform
import subprocess

def main():
    root=Path(__file__).resolve().parent
    h=hashlib.sha256()
    def add(name,data):
        name=name.encode()
        h.update(len(name).to_bytes(8,'big'));h.update(name)
        h.update(len(data).to_bytes(8,'big'));h.update(data)
    for file in sorted(root.rglob('*.lean')):
        if any(x.startswith('.') for x in file.relative_to(root).parts):continue
        add(str(file.relative_to(root)),file.read_bytes())
    for name in ('lean-toolchain','lakefile.toml','lakefile.lean','lake-manifest.json'):
        f=root/name
        if f.is_file():add(name,f.read_bytes())
    assert (root/'lake-manifest.json').is_file(),'resolve dependencies before computing the key'
    add('lean-version',subprocess.check_output(['lean','--version'],cwd=root))
    add('platform',platform.machine().encode()+b'/'+platform.system().encode())
    print(h.hexdigest())

if __name__=='__main__':main()
