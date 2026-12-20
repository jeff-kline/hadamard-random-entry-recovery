#!/usr/bin/env bash
# Run from lean/. Only Lake build output goes through the summarizer.
set -euo pipefail
target=${1:?usage: bash scripts/build.sh LocalCount[.Module]}
[[ $target =~ ^LocalCount(\.[[:alnum:]_]+)*$ ]] || exit 2
if [[ ${LEAN_FULL_LOG:-0} = 1 ]]; then
  exec lake build "$target"
fi
mkdir -p ../build/lean-logs
# GitHub gives each run step its own action name. Local rebuilds reuse one file per target.
logfile="../build/lean-logs/$target${GITHUB_ACTION:+-$GITHUB_ACTION}.log"
: > "$logfile"
echo "Building $target (diagnostics: $logfile)"
lake build "$target" 2>&1 | LC_ALL=C awk -v logfile="$logfile" -f scripts/build-log.awk
