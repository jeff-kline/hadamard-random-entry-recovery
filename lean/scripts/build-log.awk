# Keep the unabridged beginning of each build, without spooling an unbounded log.
# Lake prints one severity header per diagnostic followed by multiline detail.
BEGIN { limit = 4194304 }
{
  if (!capped) {
    bytes += length($0) + 1
    if (bytes <= limit) print > logfile
    else {
      capped = 1
      print "Saved log reached 4 MiB. Further errors still appear on the console."
    }
  }
}
# Older Lake output can repeat this once for every transitive import.
/^warning: .*imports .* from package .*designed for use with the module system/ {
  advisory++
  next
}
# Only skip known continuation lines. Unexpected messages end the block.
detail && !/error:|fatal:|panic:|PANIC|uncaught exception|sorryAx/ {
  if (/^($|[[:space:]]|Hint: |Note: |instead of$|consider restructuring your )/) next
  if (/^(If you'd rather continue using |open Lean.Parser.Tactic in|```|macro "push_neg")/) next
  if (/^(The goal is a proposition|The difference between `have`|But this is not relevant for proofs)/) next
}
{ detail = 0 }
/^warning: (LocalCount|HadamardCount|Submission)\/.*\.lean:[0-9]+:[0-9]+: / {
  if (/has been deprecated/) deprecated++
  else if (/Unused tactic linter:|this tactic is never executed|automatically included section variable/ ||
           /is not explicitly referenced|This simp argument is unused|Try this: |where .* would suffice/ ||
           /already closes the goal|use `theorem` instead of `def`/) lint++
  else { print; next }
  detail = 1
  next
}
/^⚠ \[[0-9]+\/[0-9]+\] (Built|Replayed) (LocalCount|HadamardCount|Submission)[. ]/ { next }
{ print }
END {
  if (deprecated + lint + advisory)
    printf "Lake warning summary: %d deprecated, %d lint/style, %d module advisories. See %s\n", deprecated, lint, advisory, logfile
}
