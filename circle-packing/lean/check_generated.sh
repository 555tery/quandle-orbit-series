#!/usr/bin/env bash
# Run from circle-packing/lean after lake build.
set -euo pipefail
out="$(cd "$1" && pwd)"
prefix="${2:-}"
lake env bash -euo pipefail -c '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  shopt -s nullglob
  prefix="$2"
  for f in "${prefix}"TraceRows*.lean "${prefix}"TraceTarget.lean "${prefix}"TraceChunks*.lean "${prefix}"TraceMerge.lean; do
    echo "Checking $f"
    lean -o "${f%.lean}.olean" "$f"
  done
  if [ -f "${prefix}TraceFrontier.lean" ]; then
    echo "Checking ${prefix}TraceFrontier.lean"
    lean -o "${prefix}TraceFrontier.olean" "${prefix}TraceFrontier.lean"
  fi
' _ "$out" "$prefix"
