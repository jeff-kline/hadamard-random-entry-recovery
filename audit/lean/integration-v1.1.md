# Lean v1.1 integration and fidelity audit (commit 13422f7, branch `lean`)

Status: COMPLETE (2026-12-20). Target commit 899ce81 (13422f7 and 2bb1af2 superseded; see "Target change").

Auditor stance: cold, adversarial; read-only. Proof correctness is left to the Lean kernel (CI); this
audit checks that what is kernel-checked is what is claimed.

## Q1 Unchanged statements (DONE)

`git diff --stat v1.0.0..13422f7 -- lean/ ':!lean/vendor' ':!lean/LocalCount/Integration' ':!lean/rounds' ':!lean/scripts'`
lists only `lean/lakefile.toml` (+31) and `lean/lake-manifest.json` (+18). No pre-existing `.lean`
file changed (including `Defs.lean`, `Statements.lean`, `RandomSigns.lean`, `Adaptive/Defs.lean`,
`Adaptive.lean`, `Final.lean`, all of `L4Plus/`, and the root audit files). `lean/lean-toolchain`
is unchanged (v4.37.0-rc2) and the Mathlib `rev` in lakefile.toml is unchanged (f6cd0673). The
lakefile additions are two `path` requires (vendored packages) and four new `lean_lib` targets; the
manifest additions are the two matching `path` package entries. Hence every v1.0.0 definition and
statement named in the brief (`LocalCountStatement`, `LocalCountBound`, `hadamards`, `badMasks`,
`badSets`, `predErr`, `Nscale`, `completionProb`, `uniqueCompletionProb`, `Strategy`/`cost`/`rounds`/
`result`, `AllInputs`, `BallEstimate`, `CatalogueEstimate`, `dualBound`, `c1`, `Vol`, `Lower`) is
byte-identical to v1.0.0.

## Q5 Vendored-code integrity (DONE)

- All 349 unmodified vendored files match `lean/vendor/UPSTREAM.sha256` (`shasum -a 256 -c`); the
  20 mismatches are exactly the 19 files listed in VENDOR.md plus the self-entry for
  `UPSTREAM.sha256` (recorded as the empty-file digest e3b0c442..., an artifact of hashing the file
  while it was being written; harmless but worth one line in VENDOR.md). Files on disk but not
  listed: the two `lakefile.toml` (declared as ours) and `VENDOR.md`. No listed file is missing.
- Independent anchor (stronger than the requested 30-file sample): every one of the 368 files of the
  pristine commit 1e0759e has the same git blob id as the corresponding file in the upstream tree
  `benblackthorn/formalizations@6b090d542ac1a7ccc1139fc3451ee180084d789a` (fetched with
  `gh api .../git/trees/<sha>?recursive=1`; `annals_reverse_minkowski/X` maps to
  `hadamard-counting/vendor/annals_reverse_minkowski/X`): match=368, mismatch=0, missing=0.
- All 19 modified files carry exactly one header line
  `-- Modified for Mathlib f6cd0673 in hadamard-random-entry-recovery: ...`.
- Statement lines: `git diff -U0 1e0759e 13422f7 -- 'lean/vendor/*.lean'` was read in full. Three
  declaration-signature/body lines did change, all by renaming only:
  `private def circleArgument` (body `fourier 1` -> `AddCircle.fourier 1`) and
  `private theorem fourier_nat_pow` (statement, same rename) in
  `HadamardCount/LatticePoints/CharacterApproximation.lean`; `lemma mollV_eq_conv` (statement,
  `ContinuousLinearMap.smulRightL ℝ ℝ E` -> `StrongDual.smulRightL ℝ ℝ E`) in
  `.../GaussianMeasure/weighted_energy_identity_moll_measurable.lean`. Checked against Mathlib
  f6cd0673 source: `Mathlib/Analysis/Fourier/AddCircle.lean` has
  `@[deprecated (since := "2026-11-03")] alias fourier := AddCircle.fourier` (same constant), and
  `Mathlib/Analysis/Normed/Operator/Bilinear.lean` defines
  `protected abbrev _root_.StrongDual.smulRightL ... := .smulRightL 𝕜 𝕜 𝕜 E' Fₗ'` (the old
  three-argument map under its new name). So no vendored statement changed in meaning. All other
  edits are inside proofs (`have`, `rw`, `simp`, `change`, `exact`) or add an `import`/`public
  import`. Commit b497a79's message "proof-only edits" and the VENDOR.md table are accurate in
  substance; strictly, two statement lines and one private def body changed by name qualification.
  Soundness note: even a changed vendored statement could not weaken the claim, because the final
  declarations are checked against the unchanged `LocalCount` types; vendored statements matter
  only for attribution ("Blackthorn's results").

## Target change (coordinator message during the audit)

CI run 50590890278 at 13422f7 failed in step 27 "Unconditional consequences (v1.1)":
`error: LocalCount/Integration/Unconditional.lean:40:6: failed to synthesize instance of type class`,
and the same log shows `'LocalCount.Unconditional.recovery_replacement' depends on axioms: [propext,
sorryAx, Classical.choice, Quot.sound]` followed by `error: build failed` (exit code 1). The claim as
stated "at commit 13422f7" is therefore WRONG for 13422f7: `recovery_replacement` did not compile
there. The fix 2bb1af2 (`git diff 13422f7 2bb1af2`: one line, `open Classical` after
`noncomputable section` in `Unconditional.lean`; nothing else) is the audited target from here on.
All Q1 and Q5 findings above hold verbatim for 2bb1af2 (the only file changed is
`Unconditional.lean`). The worktree HEAD is 2bb1af2. Disclosure: the auditor ran one `git fetch` (it
updates remote-tracking refs only; no checkout, commit or push).

The failed run is useful evidence that the gate is not vacuous: an elaboration error in a wrapper
makes `lake build` fail (pipefail in `scripts/build.sh`), so the step fails before the axiom check;
had the build somehow passed, `check-axioms.sh` would have rejected the `sorryAx` line.

## Q2 Wrapper fidelity (DONE)

Paper statements reconstructed first (from `paper/main.tex` lines 68-185), then compared with
`Unconditional.lean` and the v1.0.0 conditional theorems in `Statements.lean`, `RandomSigns.lean`,
`Adaptive.lean`.

- Proof shape. Every wrapper is `obtain ⟨C, hC⟩ := local_count` followed by `exact` of the unchanged
  conditional theorem. `exact` forces the wrapper's elaborated statement to be definitionally equal
  to the conditional theorem's conclusion with that `C`, so a wrapper cannot say something different
  from the audited v1.0.0 statement (whose fidelity was audited for v1.0.0; not re-audited here
  beyond the spot checks below).
- Quantifier order. In each `∃ C` / `∃ K'` wrapper the constant is introduced before `n`, `H`, `q`
  (or `F`, `b`), matching "there is an absolute constant". Correct.
- Theorem 1.1, three models (`recovery`, `recovery_bernoulli`, `recovery_replacement`). The paper
  has one constant `C'` for all three models; Lean has three separate `∃ C` theorems. Equivalent: each
  statement is monotone in `C` (for `n ≥ 2`, `log n > 0`, so `2C/log n ≤ q` for larger `C` implies it
  for smaller `C`), so the maximum of the three witnesses serves all three. Counts are used instead of
  probabilities (`badMasks.card ≤ δ·C(n², s)`; Bernoulli mass sum over `badSets`; filtered draw
  sequences `≤ δ·(n²)^s`), which are the probabilities times the sample-space sizes. `C' = 2C`.
  Range `q ∈ [2C/log n, 1]`, `n ≥ 2`, `H ∈ hadamards n`, `s = ⌈q n²⌉`: as in the paper. CONFIRMED.
- Decidability instance in `recovery_replacement` (coordinator's question). The filter predicate
  `∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn (univ.image f) H Y` has no computable `Decidable` instance
  (`AgreeOn` is a plain `def`), which is why 13422f7 failed. With `open Classical` placed exactly as in
  `Statements.lean` (after `noncomputable section`), both statements are elaborated by the same
  instance search with `Classical.propDecidable` as fallback. Even if the two searches picked
  different instances (Unconditional.lean also imports vendored code), (a) `exact` would have to
  accept them as definitionally equal for the file to compile, and (b) the meaning cannot differ:
  `Decidable p` is a subsingleton, so `Finset.filter` gives the same finset for any instance
  (`Finset.filter_congr_decidable`). So the statement is the same proposition as
  `recovery_replacement_of_local`'s conclusion. CONFIRMED by argument; the compile itself is
  confirmed only by the 2bb1af2 CI run (see Q4).
- Corollary 1.5 (`prediction`). Hypotheses `n ≥ 2`, `F ⊆ 𝓗_n`, `F` nonempty, `b < n²` match the paper
  (`0 ≤ b` is automatic for `ℕ`). IMPRECISE (note): the paper says "with `C` from Theorem 1.2"; the
  wrapper has its own `∃ C` and does not say that this `C` satisfies `LocalCountBound C`. The linked
  form `∃ C, LocalCountBound C ∧ ...` is available in the development (conditional theorem +
  `local_count`) but is not what the wrapper states. Mathematical content (existence of an absolute
  constant) is preserved; not must-fix.
- Corollary 1.6 (`counting_iff_prediction`). No constant appears in the paper's statement; obtaining
  `C` inside the proof for each `S` is correct (the proposition does not depend on `C`). Hypotheses
  `S.Infinite`, `∀ n ∈ S, 𝓗_n ≠ ∅`; limits along `atTop ⊓ 𝓟 S`: as in the paper. CONFIRMED.
- Corollary 1.7 (`random_signs`). All four parts of the paper are present: the two-sided bound on
  `p_n`; the conditional uniqueness in the multiplied form `(1-δ)p_n ≤ P(unique)` (equivalent to the
  conditional-probability form when `p_n > 0`, and the paper's "trivial if δ ≥ 1" case is covered);
  the `log₂` form under `δ ≤ 1/2`; and `p_n ≤ exp(C n²/log n − s log 2)`, which implies the paper's
  `exp(−(2 log 2 − 1) C N_n)` because `s ≥ q n² ≥ 2C N_n`. Same IMPRECISE note as 1.5 (the paper ties
  `C` to Theorem 1.2 and `C' = 2C`; the wrapper's `C` is existential and untied). CONFIRMED otherwise.
- Corollary 1.10 (`adaptive_hadamard`). `Strategy` is an inductive decision tree whose `result`,
  `cost`, `rounds` read the hidden word only through answers to the queried sets (checked in
  `Adaptive/Defs.lean`), so identification is genuine, not vacuous. `cost ≤ K' n²/log n` and
  `rounds ≤ K' (log n)²` for every `H ∈ 𝓗_n`, `n ≥ 2`, `𝓗_n ≠ ∅`: matches "at most `K' n²/log n`
  entry queries, in `O(log² n)` rounds". CONFIRMED.
- Vacuity. `LocalCountBound C` is not trivially satisfiable for a fixed `C` (the trivial bound
  `N_H(d) ≤ 2^{n²}` would need `C ≳ n log n`), and the wrappers' hypotheses are satisfiable for all
  large `n` (`q = 1` once `log n ≥ 2C`). No wrapper is vacuous.
- Not covered by the claim, and still not formalized: Remark 1.8 (noise) and the last sentence of
  Proposition 1.4 (optimality of Theorem 1.1). Any v1.1 wording such as "all main results are
  formalized unconditionally" must keep these exclusions.

## Q3 Trust base (DONE, by source inspection)

Searched every `.lean` file under `lean/LocalCount`, `lean/vendor` (all 363 vendored files, a
superset of the import closure) and the root audit files for `axiom`, `opaque`, `unsafe`,
`@[extern]`, `implemented_by`, `csimp`, `native_decide`, `ofReduceBool`, `sorry`, `admit`,
`skipKernelTC`, `syntax`/`macro`/`macro_rules`/`elab`/`elab_rules`/`notation`/`infix`/`prefix`/
`postfix`, and `set_option`.
- No `axiom`, `opaque`, `unsafe`, `extern`, `implemented_by`, `csimp`, `native_decide`,
  `ofReduceBool`, `sorry`, `admit` or kernel-skipping option anywhere.
- Notation: only `local notation` abbreviations (e.g. `"E" => EuclideanSpace ℝ (Fin n)`,
  `"VC" => Submission.Voronoi.voronoi`); no syntax extensions, macros or elaborators.
- `set_option` kinds: `autoImplicit` (85), `maxHeartbeats` (59), `linter.*` (69). Nothing else.
- Vendored namespaces are `HadamardCount.*`, `Submission.*`, `Commons.*`, `BernsteinAux`; no vendored
  file mentions `LocalCount`. Lean 4 rejects redeclaring an existing constant, so Mathlib names cannot
  be redefined; vendored code could only add lemmas/instances, which cannot change the meaning of the
  wrappers because of the `exact` argument in Q2.
- Name resolution. `LocalCount.local_count` is declared once (`CheckpointB.lean:27`); there is no
  other `local_count` in any namespace (`git grep`). Inside `namespace LocalCount.Unconditional` the
  identifier `local_count` resolves to it. All `#print axioms` lines use fully qualified names after
  `end` of the namespace. Its type is the constant `LocalCount.LocalCountStatement`, whose definition
  is unchanged since v1.0.0 (Q1).
- Cross-check with whole-word `grep -w`: `sorry` 0 files, `native_decide` 0, `opaque` 0, `unsafe` 0,
  `implemented_by` 0, `extern` 0, `ofReduceBool` 0, `macro`/`elab`/`syntax` 0; the only `axiom`
  hit is prose in a doc comment (`L4/Contracts.lean:13`, "None of these is an axiom"), and the two
  `admit` hits are the English verb in vendored doc comments.

## Q4 CI evidence (workflow and script DONE; run result see bottom)

Workflow `.github/workflows/lean.yml` at 2bb1af2:
- Each new target is built by its own step with `bash scripts/build.sh <module>` and then re-elaborated
  with `lake env lean <file> | tee <report>` and checked with `scripts/check-axioms.sh`:
  Track A (`CheckpointA`, 5 names), vendored closure (`VendorCheck`, 6 Blackthorn names), Track B
  (`CheckpointB`: `ball_estimate`, `catalogue_estimate`, `LocalCount.local_count`), and
  "Unconditional consequences (v1.1)" (`Unconditional`: `LocalCount.local_count` and all seven
  wrappers). The job runs bash with pipefail, so a failing `lake build` or `lean` fails the step;
  the steps use `if: always() && !cancelled()`, so they run even after an earlier failure, and any
  failing step fails the job.
- `check-axioms.sh` is sound as a positive check: it joins Lean's wrapped `#print axioms` lines,
  rejects any `sorryAx`/`ofReduceBool` anywhere in the report, and for each named declaration
  requires the exact fixed string `'<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`.
  A missing line, an extra axiom (any other name inside the brackets, e.g. `Lean.trustCompiler` or a
  custom axiom), a different order, or the wording "does not depend on any axioms" all fail (the last
  is a conservative false alarm, not a soundness gap). The leading quote prevents a suffix match on
  a same-named declaration in another namespace (`'X.LocalCount.local_count'` does not contain
  `'LocalCount.local_count'`).
- Minor gaps (notes): the older steps' source-level placeholder grep (`sorry|admit|native_decide|
  ^axiom|unsafe|implemented_by` over the import closure) is not run over the vendored files (the
  `closure.sh` script only follows project-local files); the axiom check covers the same risks
  semantically. The green evidence so far comes from cached builds: in run 50590201260 the vendored
  and older modules were "Replayed" from the Actions cache and only the Track B modules were "Built"
  in that run. Cached `.olean` files were produced by earlier runs of the same workflow, so this is a
  provenance note, not a soundness defect; v1.0.0's release record used an uncached run
  (`workflow_dispatch` with `clean=true`, run 50567591990), and v1.1 has no uncached run yet (GAP for
  the release record).
- Run 50590201260 (91c2a8d, branch `lean-b`): conclusion success, all steps success through step 26
  "Track B". Quoted from its log:
  `'LocalCount.Integration.ball_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]`
  `'LocalCount.Integration.catalogue_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]`
  `'LocalCount.local_count' depends on axioms: [propext, Classical.choice, Quot.sound]`
  `axioms: 3 declarations, standard axioms only`
  and for the vendored closure, `axioms: 6 declarations, standard axioms only` (e.g.
  `'HadamardCount.LatticePoints.log_card_ball_le' depends on axioms: [propext, Classical.choice, Quot.sound]`,
  `'HadamardCount.Multiscale.exists_catalogue_span_vectors' depends on axioms: [propext, Classical.choice, Quot.sound]`).
  `git diff 91c2a8d 2bb1af2` touches only `Unconditional.lean`, `lakefile.toml` (+1 lib),
  `lean.yml` (+1 step) and a ledger file, so this run fully covers `local_count` at 2bb1af2
  (CheckpointB and its closure are byte-identical).
- Run 50590890278 (13422f7): FAILURE, see "Target change" above.

## Q6 Reproduction (DONE)

- `lean/lakefile.toml` has `defaultTargets = ["LocalCount"]`; `LocalCount.lean` does not import
  anything under `LocalCount/Integration/` (stated in the lakefile comments and the Track B ledger).
  So plain `lake build`, the README command `cd lean && lake exe cache get && lake build LocalCount`,
  and `make lean` do not build `local_count` or any wrapper.
- `lean/LocalCountAudit.lean` (168 `#print axioms`) and `evidence/lean-axioms.txt` contain no
  Integration or Unconditional declaration (only `local_count_of_inputs` and the L4 conditional
  forms). `make lean` would print MATCH at v1.1 while checking nothing new.
- Missing from README "To build locally" and `VERIFICATION.md` for v1.1: (1) the commands
  `bash scripts/build.sh LocalCount.Integration.Unconditional` (or `lake build Unconditional`) and
  `lake env lean LocalCount/Integration/Unconditional.lean`, with the expected eight axiom lines,
  or an `evidence/` file for them and a `make` target comparing it; (2) that `lake exe cache get`
  covers Mathlib only and the 363 vendored files are compiled locally (time and memory not stated);
  (3) the vendored packages and their licence in the build description; (4) the CI run id (and an
  uncached run) for v1.1.

## Q7 Paper/README drift (DONE)

Sentences that become false or stale once v1.1 is claimed (one-line notes only):

`paper/main.tex`
- l.57 (abstract): "The local counting theorem and its main consequences are formally verified
  conditional on five explicitly stated lattice facts from the literature." -> now unconditional
  (scope: Thm 1.1, Cors 1.5-1.7, 1.10; not Remark 1.8 or Prop 1.4's last sentence).
- l.201: "Blackthorn reports that his Lean supplement ... formalizes ...; we have not replayed it."
  -> part of it (the closure of five modules, 363 files) is now vendored, patched and compiled; say so
  and keep "not replayed" only for the rest.
- l.201: "Lemma~\ref{lem:cheap} applies a step ... to arbitrary rational subspaces; that use is not
  covered by~\cite{BlLean}." -> still literally true of BlLean, but now covered by this repository's
  `Integration/Catalogue.lean`; add that.
- l.634, whole paragraph: "its formal verification is conditional"; "which it takes as hypotheses and
  does not prove"; "we have not replayed that formalization or connected it to ours"; "A separate AI
  review, not machine-checked, found ..." (superseded by a machine check); "Lean also records the
  unconditional statement ... as a proposition, without proof"; "take the conclusion of Theorem 1.2
  as a hypothesis, so with the conditional theorem they hold under the same five facts". All stale.
- l.630 "It contains no unproved statement, and every formal proof uses only Lean's standard axioms."
  -> stays true; add that it now includes vendored Apache-2.0 code by Blackthorn and contributors.
- l.43 `\date{... Version 1.0.0 ...}` line -> version bump.
- BlLean bibitem (l.646): cite the exact upstream commit 6b090d5 that is vendored.

`README.md`
- l.15 (intro, frozen abstract): same sentence as paper l.57.
- l.33 "verified conditional on five explicitly stated lattice facts ..., which Lean takes as
  hypotheses".
- l.35 "that use is not covered by Blackthorn's Lean files" -> add that v1.1 covers it.
- l.41 "which we have not replayed. Our Lean formalization does not use it: it takes the lattice
  facts it needs as hypotheses, and the two formalizations are not yet connected." -> false.
- l.56 table row "formalized in Lean 4 conditional on five lattice facts that Lean takes as
  hypotheses"; and l.54 row for Theorem 1.1 "and the results that depend on them" (could now say
  formalized).
- l.60-67 "Theorem 1.2: unconditional on paper, conditional in Lean ... does not prove them ... we have
  not replayed that formalization or connected it to ours ... A separate AI review ... Lean also
  records the unconditional statement ... without proof, for future integration." -> stale.
- l.68 "Consequences ... hold under the same five facts." -> stale.
- l.70 "Planned for version 1.1. Connect this formalization to Blackthorn's ..." -> done.
- l.72 build command builds only `LocalCount` (see Q6).
- l.58 "The CI workflow checks both on every change" -> true, but the license line (l.82,
  "The paper and code are available under GPL-3.0-only") needs the Apache-2.0 exception for
  `lean/vendor/` (VENDOR.md states it; README does not).
- Status line l.5 and Citation section -> v1.1 metadata.

`VERIFICATION.md` l.11, l.13 ("the five lattice facts on which its Theorem 1.2 is conditional").

Lean docstrings in unchanged v1.0.0 files (not statements; editing them would change files the
claim says are unchanged, so leave them or add a note):
- `Statements.lean` on `LocalCountStatement`: "The paper proves it; this formalization does not. It
  is recorded for fidelity and future integration."
- `Statements.lean` header: "its conditional formal verification is `local_count_of_inputs`".
- `Final.lean` header: "`LocalCountStatement` ... is the unconditional statement; the paper proves it."

## Target change 2: 2bb1af2 -> 899ce81

- Run 50591338814 at 2bb1af2: `Built LocalCount.Integration.Unconditional`, `Build completed
  successfully (19448 jobs).`, so all eight declarations were elaborated and kernel-checked; the
  re-elaboration printed, for each of the eight, e.g.
  `'LocalCount.local_count' depends on axioms: [propext, choice, Quot.sound]` and
  `'LocalCount.Unconditional.recovery_replacement' depends on axioms: [propext, choice, Quot.sound]`,
  then `missing or non-standard axiom report for LocalCount.local_count`, exit 1. Cause: `open
  Classical` at file scope (inside the unclosed `noncomputable section`) was still active at the
  `#print axioms` lines, and Lean prints `Classical.choice` relative to open namespaces. The checker
  failed closed, which is the correct behaviour for a literal positive check. `choice` here is
  `Classical.choice`: no `axiom` is declared anywhere in the sources (Q3). The same short form appears
  in build-time info lines of pre-existing files with `open Classical` (e.g. `L4Plus/CheapClasses.lean`,
  `L4Plus/QuotCount.lean`); those lines are not parsed by any checker (the v1.0.0 checks read
  `FinalAudit.lean`/`LocalCountAudit.lean` output, which print full names).
- 899ce81 (`git diff 2bb1af2 899ce81`: only `open Classical` -> `open scoped Classical` in
  `Unconditional.lean`). In Lean 4 core, `Classical.propDecidable` is a `scoped instance (priority :=
  low)` in namespace `Classical`; `open scoped Classical` activates exactly that instance without
  opening the names, so instance resolution in the wrappers is the same as under `open Classical` in
  `Statements.lean` (and in any case `exact` plus `Decidable` being a subsingleton rule out a change
  of meaning; Q2). Q1, Q3, Q5 unchanged for 899ce81 (only `Unconditional.lean` differs from 13422f7).

## Per-claim table

| ID | claim | outcome | evidence | must-fix? |
| --- | --- | --- | --- | --- |
| C0 | "At commit 13422f7" the development proves the listed results | WRONG | Run 50590890278: `Unconditional.lean:40:6: failed to synthesize instance`; `recovery_replacement` depends on `sorryAx`; build failed. 2bb1af2 compiled but its CI was red (checker string) | restate the commit as 899ce81 (if its run is green) |
| C1 | `LocalCount.local_count : LocalCountStatement`, no hypotheses | CONFIRMED | `CheckpointB.lean:27`; green in run 50590201260: `'LocalCount.local_count' depends on axioms: [propext, Classical.choice, Quot.sound]`, `axioms: 3 declarations, standard axioms only`; CheckpointB closure byte-identical at 899ce81 | no |
| C2 | Unconditional Thm 1.1 (three models), Cors 1.5, 1.6, 1.7, 1.10 | CONFIRMED (compiles at 2bb1af2; 899ce81 see bottom) | wrappers are `exact` of unchanged conditional theorems; run 50591338814 built them | no |
| C3 | Wrapper fidelity to the paper | CONFIRMED, IMPRECISE notes | Q2: quantifier order right; no vacuity; Decidable instance cannot change meaning; 1.5/1.7 constants not tied to Thm 1.2's `C`; Thm 1.1 as three `∃ C` (equivalent by monotonicity) | no |
| C5 | No v1.0.0 statement changed | CONFIRMED | Q1 diff: only lakefile.toml/lake-manifest.json additions outside new dirs; toolchain and Mathlib rev unchanged | no |
| C6 | Trust base clean, closure incl. vendored | CONFIRMED | Q3 keyword scan; single `local_count` | no |
| C7 | Vendored code = upstream except 19 patched files | CONFIRMED | 349/349 sha256 match; 368/368 pristine blobs = upstream 6b090d5; 19 headers | no |
| C8 | Patched files change no statements | IMPRECISE | 2 statement lines + 1 private def body renamed to the same constants (deprecated alias / abbrev, checked in Mathlib f6cd0673) | no |
| C9 | CI builds each new target; positive axiom check sound | CONFIRMED (design); GAP (provenance) | Q4; green evidence so far from cached builds; no uncached v1.1 run | uncached run before release |
| C10 | Reader can reproduce v1.1 from docs | GAP | `defaultTargets = ["LocalCount"]`; README `lake build LocalCount` and `make lean` skip Integration; audit/evidence files lack v1.1 names | YES, before release |
| C11 | Paper/README consistent with v1.1 | GAP (drift) | Q7 list | YES, before release |
| C12 | `UPSTREAM.sha256` self-entry | IMPRECISE | empty-file digest recorded for itself | no |
| C13 | Stale docstrings in unchanged Lean files | IMPRECISE | `Statements.lean`, `Final.lean` | no |

C4 (the CI axiom gate for the eight Unconditional declarations) is decided by run 50591798156 at
899ce81; see the final section.

## Coverage

Checked: full diff v1.0.0..899ce81 outside vendor; full vendored diff 1e0759e..HEAD line by line;
sha256 of all 369 listed vendored files; git blob ids of all 368 pristine files against upstream
6b090d5; the 19 header lines; Mathlib f6cd0673 source for the two renamed constants;
`Unconditional.lean`, `CheckpointA/B.lean`, `Final.lean`, `Statements.lean`, `Defs.lean`,
`RandomSigns.lean`, `Adaptive/Defs.lean`, `adaptive_hadamard_of_local`'s signature; the paper's
statements of Thm 1.1, 1.2, Cors 1.5-1.7, 1.10 and the formal-verification section; keyword scan of
all project and vendored `.lean` files; `lean.yml`, `check-axioms.sh`, `build.sh`, `closure.sh`,
`check-config.sh`, lakefile, manifest; logs of runs 50590201260, 50590890278, 50591338814 (and
50591798156, bottom); README, VERIFICATION.md, Makefile.

Not checked: proof correctness (kernel/CI); fidelity of the v1.0.0 conditional statements beyond spot
checks (v1.0.0 audits); `BallEstimate`/`CatalogueEstimate` against Blackthorn's statements
(irrelevant to soundness, relevant to attribution wording); no local Lean replay (none installed);
`build-log.awk` beyond exit status under pipefail; whether an uncached build fits the 30-minute job
timeout.

## Final: run 50591798156 at 899ce81 (C4) — SUCCESS

`gh run view 50591798156`: head 899ce81f3f85a9586909ab2b9b9a20490b0ee619, conclusion success (job
156107134568). In this run `LocalCount.Integration.Unconditional` was Built (`✔/ℹ [19447/19448]
Built LocalCount.Integration.Unconditional`), CheckpointB's modules Ball, Catalogue, SharedGram,
EuclideanImage, CheckpointB were Built in the Track B step, and the vendored and older modules were
Replayed from the Actions cache. Checker output quoted from the "Unconditional consequences (v1.1)"
step:

```
'LocalCount.local_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalCount.Unconditional.recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalCount.Unconditional.recovery_bernoulli' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalCount.Unconditional.recovery_replacement' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalCount.Unconditional.prediction' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalCount.Unconditional.counting_iff_prediction' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalCount.Unconditional.random_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalCount.Unconditional.adaptive_hadamard' depends on axioms: [propext, Classical.choice, Quot.sound]
axioms: 8 declarations, standard axioms only
```

The same run's other checks: Track A `axioms: 5 declarations, standard axioms only`, vendored closure
`axioms: 6 declarations, standard axioms only`, Track B `axioms: 3 declarations, standard axioms
only`, plus the v1.0.0 steps.

| ID | claim | outcome | evidence | must-fix? |
| --- | --- | --- | --- | --- |
| C4 | Only propext, Classical.choice, Quot.sound (CI gate) at 899ce81 | CONFIRMED | quoted above, run 50591798156 green | no |

Restated claim that this audit supports: "At commit 899ce81 the Lean development proves Theorem 1.2
(`LocalCount.local_count : LocalCount.LocalCountStatement`) with no hypotheses, and unconditional
versions of Theorem 1.1 (three observation models) and Corollaries 1.5, 1.6, 1.7 and 1.10 in
`LocalCount/Integration/Unconditional.lean`, using only propext, Classical.choice and Quot.sound
(CI run 50591798156, cached build); no definition or statement released in v1.0.0 changed." The
original wording "at commit 13422f7" is false (that commit does not compile).

Must-fix before claiming/releasing v1.1: (1) cite 899ce81 (or later), not 13422f7; (2) reproduction
docs and evidence for the v1.1 targets (Q6); (3) the paper/README/VERIFICATION drift (Q7).
Notes: constant linkage in Cors 1.5/1.7 (IMPRECISE); Thm 1.1 as three `∃ C`; rename-only statement
edits in 3 vendored lines; `UPSTREAM.sha256` self-entry; no uncached v1.1 run yet; vendored files not
in the source-level placeholder grep (covered by the axiom check); stale docstrings in
`Statements.lean`/`Final.lean`.

VERDICT: SOUND-WITH-NOTES
must-fix: 3; notes: 7
