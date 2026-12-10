#!/usr/bin/env python3
"""Assemble already checked 10--13 bounds into the original prefix interface.

Only proof-bearing modules are imported. The result is not inferred from
the number of files or a successful numerical search.
"""
from pathlib import Path
import argparse
import json
import shutil

def main():
    p=argparse.ArgumentParser()
    p.add_argument('shards',type=Path)
    p.add_argument('out',type=Path)
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=False)
    for n in range(10,14):
        d=a.shards/f'prefix-{n}-proof'
        order=(d/'build-order.txt').read_text().splitlines()
        report=json.loads((d/'verification.json').read_text())
        assert set(order)=={x['module'] for x in report['modules']}
        assert f'Prefix{n}Complete' in order
        for name in order:
            for ext in ('.lean','.olean'):
                dst=a.out/(name+ext)
                assert not dst.exists(),name
                shutil.copy2(d/(name+ext),dst)
    src="""import CirclePacking21PrefixBridge
import Prefix10Complete
import Prefix11Complete
import Prefix12Complete
import Prefix13Complete
open LeapsInBounds LeapsInBounds.CircleInCircle
open CirclePacking21.PrefixBounds
namespace PrefixAllComplete
theorem large : LargePrefixBounds := by
  apply large_of_four
  · convert Prefix10Complete.lower using 1 <;> norm_num
  · convert Prefix11Complete.lower using 1 <;> norm_num
  · convert Prefix12Complete.lower using 1 <;> norm_num
  · convert Prefix13Complete.lower using 1 <;> norm_num
theorem all (k : ℕ) (h1 : 1 ≤ k) (h13 : k ≤ 13) :
    LowerBound k (1+(lowRad k:ℝ)) :=
  certified_thirteen large k h1 h13
#print axioms large
#print axioms all
end PrefixAllComplete
"""
    (a.out/'PrefixAllComplete.lean').write_text(src)
    (a.out/'build-order.txt').write_text('PrefixAllComplete\n')
if __name__=='__main__':main()
