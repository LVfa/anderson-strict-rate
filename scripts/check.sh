#!/bin/sh
# SPDX-License-Identifier: MIT
set -eu

case "$#:${1-}" in
    0:|1:--fresh) ;;
    *) printf '%s\n' 'Usage: sh scripts/check.sh [--fresh]' >&2; exit 2 ;;
esac

cd "$(dirname "$0")/../formal"

lake --version
lake build
audit=$(lake env lean VerifyBoundary.lean)
printf '%s\n' "$audit"

declarations=$(awk '$1 == "#print" && $2 == "axioms" { print $3 }' VerifyBoundary.lean)
count=0
for decl in $declarations; do
    line="'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fqx "$line"; then
        printf 'Missing or unexpected axiom report for %s\n' "$decl" >&2
        exit 1
    fi
    count=$((count + 1))
done
if [ "$count" -eq 0 ]; then
    printf '%s\n' 'No axiom queries found in VerifyBoundary.lean.' >&2
    exit 1
fi
printf 'Checked the axiom reports for %d declarations.\n' "$count"

if [ "${1-}" = --fresh ]; then
    for module in Anderson.Boundary Anderson.FourCycle; do
        printf 'Replaying %s in a fresh kernel.\n' "$module"
        lake env leanchecker --fresh "$module"
        printf 'Fresh kernel replay passed for %s.\n' "$module"
    done
fi
