#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 parameters.py
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined generate_exact.cpp -o generate_exact
./generate_exact
sha256sum -c SHA256SUMS
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined replay.cpp -o replay
./replay
python3 log_bound.py
