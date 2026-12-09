#!/usr/bin/env python3
"""Generate a Lean module with the ORIGINAL rational local inputs.
The generator is not trusted: the resulting Lean file must check in the kernel.
Run from circle-packing/lean, passing the original ZIP.
"""
import argparse
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

EXPECTED = "30a545595e13c09f9565f4e122ae95cafa2c0888af27759901f5adfaa6aee290"
p = argparse.ArgumentParser()
p.add_argument("archive", type=Path)
a = p.parse_args()
assert hashlib.sha256(a.archive.read_bytes()).hexdigest() == EXPECTED
with ZipFile(a.archive) as z:
    d = json.loads(z.read("n21_phase/local_exact_data.json"))
    refined = json.loads(z.read("n21_phase/refined_root.json"))
    local = json.loads(z.read("n21_phase/local_exact.json"))
assert len(d["x"]) == 37 and len(d["M"]) == 37 and all(len(r)==37 for r in d["M"])
def scaled(v, scale):
    q = Fraction(v)*scale
    assert q.denominator == 1
    return str(q.numerator)
def arr(values, scale):
    return "#[" + ", ".join(scaled(v,scale) for v in values) + "]"
s = Path("CirclePacking21Data.lean").read_text()
s = s.replace("CirclePacking21.Data", "CirclePacking21.OriginalData")
s = re.sub(r"/-!.*?-/", "/-! Original rational data from the SHA-256 pinned N=21 archive. -/", s, count=1, flags=re.S)
s = re.sub(r"def xN : Array Int := #\[[^\]]*\]", "def xN : Array Int := "+arr(d["x"],10**30), s, count=1)
s = re.sub(r"def mN : Array \(Array Int\) := #\[.*?\n\]", "def mN : Array (Array Int) := #[\n"+",\n".join("  "+arr(r,10**15) for r in d["M"])+"\n]", s, count=1, flags=re.S)
s += "\nnamespace CirclePacking21.OriginalData\n"
s += "def refinedN : Array Int := "+arr(refined["center"],10**65)+"\n"
s += "def directionNum : Int × Int := ("+str(Fraction(local["direction"][0]).numerator)+", "+str(Fraction(local["direction"][1]).numerator)+")\n"
den = Fraction(local["direction"][0]).denominator
assert den == Fraction(local["direction"][1]).denominator
s += "def directionDen : Int := "+str(den)+"\n"
s += """theorem direction_unit :
    directionNum.1^2 + directionNum.2^2 = directionDen^2 := by decide

theorem refined_nested (i : Fin 37) :
    absZ (refinedN.getD i.val 0 - xN.getD i.val 0 * 10^35) +
      10^17 < 10^47 := by
  fin_cases i <;> decide

end CirclePacking21.OriginalData
"""
Path("CirclePacking21OriginalData.lean").write_text(s)
print("Generated exact original data module; run lake env lean CirclePacking21OriginalData.lean")
