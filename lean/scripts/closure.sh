#!/bin/sh
# Print the project-local import closure of a module (run from lean/).
# Usage: scripts/closure.sh LocalCount.Adaptive.Theorem
todo="$1"; seen=""
while [ -n "$todo" ]; do
  set -- $todo; m=$1; shift; todo="$*"
  case " $seen " in *" $m "*) continue;; esac
  f="$(echo "$m" | tr . /).lean"; [ -f "$f" ] || continue
  seen="$seen $m"
  for i in $(grep -E '^import ' "$f" | awk '{print $2}'); do todo="$todo $i"; done
done
for m in $seen; do echo "$m"; done
