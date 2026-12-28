import hashlib, pathlib, stat, sys, zipfile

PARTS = [
("5d2c21c4d3c42334d53720e558ad0693183a28ca2ef2b67ab355355f6c862c1c",17670891),
("be24e2b82c1c6cbd01390e451e60b2e60b0e2180993e1cb5b468dce348df4347",17542289),
("97afcb47ec7aa09591ea3359c79391e6cf03c0dc1e3fb78503ac2d9ae8a8962e",17472693),
("5b3b148e71c850a59fef104b479a8010c03ab3aa7c95d3ed0f3656527960cc2a",17544977),
("0063d6cf29ca8c2359407947557f9435010f67d0b431bc58c83d827bc601faab",17421134),
("8df9853bbb6c03d20a1072d874b46c512d334fd91e1acaef7b0fbc30424d4c37",17468006),
("c354448da5c774f172480c271d75d307c0eb44ae0e9963e51f935456844f3f92",17540208),
("ed25bed1821cb979301d1ac0bdc4b456c3b2fdb4bb0da5b51d4860c63cbc531a",17598055),
]

if not __debug__:
    raise RuntimeError("Run without -O")
src, dst = map(pathlib.Path, sys.argv[1:3])
assert src.is_dir() and not dst.exists()
dst.mkdir(parents=True)
seen = {}
size = 0
for k, (digest, nbytes) in enumerate(PARTS, 1):
    path = src / f"N23_proof_part_{k:02d}_of_08.zip"
    assert path.stat().st_size == nbytes
    assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
    with zipfile.ZipFile(path) as z:
        assert z.testzip() is None
        for info in z.infolist():
            name = info.filename
            rel = pathlib.PurePosixPath(name)
            assert not rel.is_absolute() and ".." not in rel.parts and "\\" not in name
            assert not stat.S_ISLNK(info.external_attr >> 16)
            if info.is_dir():
                continue
            data = z.read(info)
            h = hashlib.sha256(data).hexdigest()
            if name in seen:
                assert seen[name] == h
                continue
            target = dst.joinpath(*rel.parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            seen[name] = h
            size += len(data)
manifest = dst / "SHA256SUMS"
expected = {}
for line in manifest.read_text().splitlines():
    if not line:
        continue
    h, name = line.split("  ", 1)
    assert name not in expected and len(h) == 64
    expected[name] = h
assert len(expected) == 1118 and set(expected) == set(seen) - {"SHA256SUMS"}
assert all(seen[name] == h for name, h in expected.items())
assert len(seen) == 1119 and size == 250194702
print("PASS: 8 ZIPs, 1119 distinct files, 1118 manifest hashes, 250194702 bytes.")
