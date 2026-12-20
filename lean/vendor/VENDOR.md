# Vendored third-party Lean files

This directory holds a copy of part of Ben Blackthorn's Lean formalization of the counting bound for
Hadamard matrices, with the reverse Minkowski formalization bundled with it, adapted to this
project's pin (Lean v4.37.0-rc2, Mathlib f6cd0673). Upstream targets Lean v4.36.0 and Mathlib
fc4f59e.

- Upstream: https://github.com/benblackthorn/formalizations, commit
  6b090d542ac1a7ccc1139fc3451ee180084d789a, directory `hadamard-counting` (Lean 4 proofs, version
  1.1.0, doi:10.5281/zenodo.24952985).
- `hadamard-counting/` holds the 62 `HadamardCount` files; `annals_reverse_minkowski/` holds the 300
  `Submission` files and `ChallengeDeps.lean` of the bundled package `vendor/annals_reverse_minkowski`.
  Together they are the import closure of `HadamardCount.LatticePoints.BinomialBound`,
  `HadamardCount.LatticePoints.Gaussian.GramCovolume`,
  `HadamardCount.Counting.SingleScale.StableBallCount`,
  `HadamardCount.Counting.Multiscale.MultiscaleStages` and `Submission.Uncrossing`. Files outside
  that closure were not copied.
- License: Apache License 2.0. The upstream `LICENSE` files, the bundled package's `NOTICE` and
  `PROVENANCE.md` (crediting its contributors and statement authors) and the upstream README are kept
  unchanged. The rest of this repository is GPL-3.0-only; these files remain under Apache-2.0.
- `UPSTREAM.sha256` gives the SHA-256 digest of every file as copied from upstream.
- The two `lakefile.toml` files are ours: upstream's pin Lean v4.36.0 and set `-DwarningAsError=true`,
  which on this Mathlib turns deprecation warnings into errors.

## Modified files

Each modified file carries a header line `-- Modified for Mathlib f6cd0673 in hadamard-random-entry-recovery: <summary>`.
Compare with `UPSTREAM.sha256` to see which files differ.

| File | Change |
| --- | --- |
| (none yet) | |
