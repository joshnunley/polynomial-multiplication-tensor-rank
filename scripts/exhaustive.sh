#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -B checks/identity.py
if [[ $# == 0 ]]; then
  c++ -std=c++17 -O3 -Wall -Wextra checks/flats.cpp -o "$tmp/flats"
  "$tmp/flats" square
  "$tmp/flats" rectangle
elif [[ $# == 1 && "$1" == --reference ]]; then
  for stem in audit_poly6 audit_poly57; do
    c++ -std=c++17 -O3 "checks/$stem.cpp" -o "$tmp/$stem"
    "$tmp/$stem"
  done
else
  echo "Usage: $0 [--reference]" >&2
  exit 2
fi
python3 -B checks/audit_hyperplane.py "$@"
