#!/bin/sh
# Build the finite development. An optional mathlib checkout enables real rates.
set -eu

if [ "$#" -gt 1 ]; then
  echo "Usage: sh check.sh [path-to-built-mathlib]" >&2
  exit 2
fi
if [ "$#" -eq 1 ]; then
  lib=$(cd "$1" && pwd)
fi

cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/equal-unions.XXXXXXXX")
trap 'rm -rf "$out"' EXIT

lake build EqualUnions
lake env lean -DwarningAsError=true -o "$out/Audit.olean" Audit.lean
lake env lean -DwarningAsError=true Review.lean
if [ "$#" -eq 0 ]; then
  echo 'Finite checks complete. Supply mathlib to include the limsup statements.'
  exit 0
fi

if ! cmp -s lean-toolchain "$lib/lean-toolchain"; then
  echo 'Lean versions differ. Check lean-toolchain in both directories.' >&2
  exit 1
fi

# Keep the dependency-free Lake project separate from the analytic argument.
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean:$lib/.lake/build/lib/lean"
for dir in "$lib"/.lake/packages/*/.lake/build/lib/lean; do
  if [ -d "$dir" ]; then LEAN_PATH="$LEAN_PATH:$dir"; fi
done
cd Analysis
lean -DwarningAsError=true -o "$out/Rates.olean" Rates.lean
lean -DwarningAsError=true AuditRates.lean
echo 'Finite and real checks complete.'
