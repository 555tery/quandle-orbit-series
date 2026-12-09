#!/usr/bin/env bash
# Run from circle-packing/lean after lake build.
set -euo pipefail
out="$(cd "$1" && pwd)"
lake env bash -euo pipefail -c '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  shopt -s nullglob
  for f in TraceRows*.lean TraceTarget.lean TraceChunks*.lean TraceMerge.lean; do
    echo "Checking $f"
    lean -o "${f%.lean}.olean" "$f"
  done
  if [ -f TraceFrontier.lean ]; then
    echo "Checking TraceFrontier.lean"
    lean -o TraceFrontier.olean TraceFrontier.lean
  fi
' _ "$out"
