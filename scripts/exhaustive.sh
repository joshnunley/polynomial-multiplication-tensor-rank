#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -B checks/identity.py
for stem in audit_poly6 audit_poly57; do
  c++ -std=c++17 -O3 "checks/$stem.cpp" -o "$tmp/$stem"
  "$tmp/$stem"
done
python3 -B checks/audit_hyperplane.py
