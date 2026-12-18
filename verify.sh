#!/bin/sh
# Verify both witnesses after fetching the pinned Mathlib cache.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 check_circuit.py
lake env lean --version
lake build A59
audit=$(lake env lean Audit.lean 2>&1) || { printf '%s\n' "$audit" >&2; exit 1; }
printf '%s\n' "$audit"
for name in nu_eq_energy nuOne_limit counterexample Smaller.counterexample refutation; do
    line="'A59.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fx "$line" >/dev/null; then
        echo "Unexpected dependencies or missing theorem A59.$name" >&2
        exit 1
    fi
done
replay=$(lake env leanchecker -v A59 Smaller 2>&1) || { printf '%s\n' "$replay" >&2; exit 1; }
printf '%s\n' "$replay"
for source in A59.lean A59/*.lean Smaller.lean; do
    module=$(printf '%s\n' "${source%.lean}" | tr / .)
    if ! printf '%s\n' "$replay" | grep -Fx "replaying $module" >/dev/null; then
        echo "Missing kernel replay for $module" >&2
        exit 1
    fi
done
echo 'All five dependency checks and kernel replay for both A59 witnesses passed.'
