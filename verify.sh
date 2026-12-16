#!/bin/sh
# Run from the directory containing lakefile.toml, after fetching Mathlib.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build A59
audit=$(lake env lean Audit.lean)
printf '%s\n' "$audit"
for name in nu_eq_energy nuOne_limit counterexample refutation; do
    line="'A59.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fx "$line" >/dev/null; then
        echo "Unexpected dependencies or missing theorem A59.$name" >&2
        exit 1
    fi
done
lake env leanchecker -v A59
echo 'All four dependency checks and the A59 kernel replay passed.'
