#!/usr/bin/env bash
# Exercise the real wrapper without compiling anything or touching the project build.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/lean" "$tmp/bin"
cp -R scripts "$tmp/lean/"
cd "$tmp/lean"
unset GITHUB_ACTION LEAN_FULL_LOG
export PATH="$tmp/bin:$PATH"
cat > ../bin/lake <<'STUB'
#!/usr/bin/env bash
[[ $* = 'build LocalCount' ]] || exit 2
cat >&2
exit "${TEST_STATUS:-0}"
STUB
chmod +x ../bin/lake

printf 'name = "test"\nallowNonModules = true\n[leanOptions]\n' > lakefile.toml
bash scripts/check-config.sh
printf '[leanOptions]\nallowNonModules = true\n' > lakefile.toml
if bash scripts/check-config.sh 2>/dev/null; then exit 1; fi

cat > sample <<'SAMPLE'
warning: LocalCount/A.lean:2:1: `if_neg` has been deprecated: Use `ite_eq_right` instead
Hint: Replace the deprecated name:
  if_neg
warning: LocalCount/A.lean:3:2: this tactic is never executed
Note: This linter can be disabled
warning: LocalCount/A.lean:4:3: declaration uses 'sorry'
warning: Lake configuration problem
warning: LocalCount/B.lean:1:1: This simp argument is unused:
error: LocalCount/B.lean:2:3: type mismatch
  actual versus expected
info: test depends on axioms: [sorryAx]
SAMPLE
status=0
TEST_STATUS=17 bash scripts/build.sh LocalCount < sample > console || status=$?
test "$status" = 17
cmp sample ../build/lean-logs/LocalCount.log
grep -Fq '1 deprecated, 2 lint/style' console
grep -Fq "declaration uses 'sorry'" console
grep -Fq 'Lake configuration problem' console
grep -Fq 'type mismatch' console
grep -Fq 'actual versus expected' console
grep -Fq 'sorryAx' console
if grep -Eq 'if_neg|This linter' console; then exit 1; fi
LEAN_FULL_LOG=1 bash scripts/build.sh LocalCount < sample > console 2>&1
cmp sample console

# Stream past the cap, then require a late error and a nonzero exit.
awk 'BEGIN {
  for (i=0; i<50000; i++)
    print "warning: A imports Mathlib from package mathlib, which is designed for use with the module system"
  print "error: after cap"
}' > flood
status=0
TEST_STATUS=9 bash scripts/build.sh LocalCount < flood > console || status=$?
test "$status" = 9
test "$(wc -c < ../build/lean-logs/LocalCount.log)" -le 4194304
test "$(wc -l < console)" -le 6
grep -Fq '50000 module advisories' console
grep -Fq 'after cap' console
grep -Fq '4 MiB' console
echo 'Build log checks passed.'
