#!/bin/sh
# SPDX-License-Identifier: MIT
set -eu
case "$#" in
    0) mode=build ;;
    1) mode=$1
       if [ "$mode" != --fresh ]; then
           printf '%s\n' 'Usage: sh scripts/check.sh [--fresh]' >&2
           exit 2
       fi ;;
    *) printf '%s\n' 'Usage: sh scripts/check.sh [--fresh]' >&2
       exit 2 ;;
esac

cd "$(dirname "$0")/../formal"
lake build
audit=$(lake env lean --stdin <<'LEAN'
import Anderson
#print axioms Anderson.General.matrix_AA_uniform
#print axioms Anderson.General.matrix_AA_strict
#print axioms Anderson.General.matrix_AA_residual_block
#print axioms Anderson.General.rootFactor_of_zero
#print axioms Anderson.anderson_four_dimensional
#print axioms Anderson.rational_four_cycle
#print axioms Anderson.rate_fourth_power_bracket
LEAN
)
for decl in General.matrix_AA_uniform General.matrix_AA_strict \
    General.matrix_AA_residual_block General.rootFactor_of_zero \
    anderson_four_dimensional rational_four_cycle rate_fourth_power_bracket
do
    line="'Anderson.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]"
    printf '%s\n' "$audit" | grep -F -x "$line"
done
if [ "$mode" = --fresh ]; then
    lake env leanchecker --fresh Anderson.General
    lake env leanchecker --fresh Anderson.FourCycle
fi
