#!/usr/bin/env bash
# Positive axiom check: every named declaration must be reported as depending on exactly the standard
# axioms [propext, Classical.choice, Quot.sound]. Joins `#print axioms` entries that Lean wraps over
# several lines and normalizes spaces. Usage: bash scripts/check-axioms.sh REPORT NAME...
set -euo pipefail
report=$1; shift
joined=$(awk '{ buf = (buf == "") ? $0 : buf " " $0; if (buf ~ /depends on axioms: \[/ && buf !~ /\]/) next; print buf; buf = "" }' "$report" | tr -s ' ')
if grep -E 'sorryAx|ofReduceBool' <<<"$joined"; then echo "non-standard axiom in $report"; exit 1; fi
for name in "$@"; do
  if ! grep -qF "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$joined"; then
    echo "missing or non-standard axiom report for $name"; exit 1
  fi
done
echo "axioms: $# declarations, standard axioms only"
