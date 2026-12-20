# Vendored third-party Lean files

This directory holds a copy of part of Benedek Blackthorn's Lean formalization of the counting bound for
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
| `hadamard-counting/HadamardCount/LatticePoints/Gaussian/BinomialLog.lean` | import Mathlib.Data.Nat.Choose.Bounds for Nat.choose_le_pow_div |
| `hadamard-counting/HadamardCount/LatticePoints/CharacterApproximation.lean` | fourier lemmas now live in namespace AddCircle; qualified names |
| `annals_reverse_minkowski/Submission/Commons/Analysis/Fourier/mFourierLift_eq_exp.lean` | qualified AddCircle.fourier and AddCircle.fourier_coe_apply |
| `hadamard-counting/HadamardCount/LatticePoints/Density/Existence.lean` | parallelepiped now takes the scalar field explicitly |
| `hadamard-counting/HadamardCount/LatticePoints/Gaussian/BoundedDensity.lean` | parallelepiped now takes the scalar field explicitly |
| `annals_reverse_minkowski/Submission/Commons/LinearAlgebra/Matrix/exists_submatrix_det_ne_zero_of_cols_linearIndependent.lean` | Matrix.finrank_span_range_col replaces rank_eq_finrank_span_cols (direction reversed) |
| `annals_reverse_minkowski/Submission/Commons/Lattice/Determinant/det_lt_of_lt_same_rank.lean` | added eq_comm to a simp set after simp-normal-form change |
| `annals_reverse_minkowski/Submission/Commons/Analysis/LogClaim/exp_neg_two_log_sq_add_lt_one.lean` | Real.exp_natCast_mul replaces exp_nat_mul (argument order swapped) |
| `annals_reverse_minkowski/Submission/Commons/Analysis/Asymptotics/integrable_pow_mul_exp_neg_sq.lean` | Real.exp_natCast_mul replaces exp_nat_mul (argument order swapped) |
| `annals_reverse_minkowski/Submission/Commons/Analysis/IntegerGaussianSum/zsum_exp_neg_mul_sq_le.lean` | Real.exp_natCast_mul replaces exp_nat_mul (argument order swapped) |
| `annals_reverse_minkowski/Submission/Commons/Analysis/Fourier/gaussian_psf_core.lean` | rewrite toLin' M to M.mulVecLin before applying the Haar-measure change of variables |
| `annals_reverse_minkowski/Submission/Poisson.lean` | parallelepiped now takes the scalar field explicitly |
| `annals_reverse_minkowski/Submission/Commons/Analysis/GaussianMeasure/heatFlow_contdiff.lean` | StrongDual.smulRightL replaces ContinuousLinearMap.smulRightL (explicit arguments changed) |
| `annals_reverse_minkowski/Submission/Commons/Analysis/GaussianMeasure/weighted_energy_identity_moll_measurable.lean` | StrongDual.smulRightL replaces ContinuousLinearMap.smulRightL (explicit arguments changed) |
| `annals_reverse_minkowski/Submission/Commons/Geometry/Convex/John/john_ellipsoid.lean` | StrongDual.smulRightL replaces ContinuousLinearMap.smulRightL (explicit arguments changed) |
| `annals_reverse_minkowski/Submission/Commons/Analysis/Sobolev/memSobolev_one_of_weak_solutionH1.lean` | SchwartzMap.memLp now takes the hypothesis p ≠ 0 |
| `annals_reverse_minkowski/Submission/Commons/Analysis/GaussianMeasure/mehler_gauge_le.lean` | public import Mathlib.Analysis.Convex.Gauge (not transitive; needed in public signatures) |
| `annals_reverse_minkowski/Submission/Commons/GeometryOfNumbers/EllNorm/continuousOn_integral_gauge_sq_gaussian.lean` | public import Mathlib.Analysis.Convex.Gauge (not transitive; needed in public signatures) |
| `annals_reverse_minkowski/Submission/Commons/Analysis/Sobolev/weakGradient_of_memSobolev_one.lean` | SchwartzMap.memLp now takes the hypothesis p ≠ 0 |
