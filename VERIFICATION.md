# Reproducing the paper

The paper has no numerical component: every theorem is proved on paper. A Lean 4 formalization checks the results listed below; the paper's section *Formal verification* states its scope.

Run `make paper` to rebuild [the PDF](paper/main.pdf) with pdfLaTeX (packages geometry, amsmath, amssymb, amsthm, fancyhdr, xcolor, booktabs, microtype, hyperref), using three passes and a fixed timestamp. Two builds give identical bytes (pdfTeX 1.40.22, TeX Live 2021).

The release manifest gives SHA-256 digests of the tracked files. Run `shasum -a 256 -c MANIFEST.sha256` in an extracted candidate to verify them. [Manifest](MANIFEST.sha256)

## Lean formalization

`make lean` builds the Lean 4 project in `lean/` (Lean v4.37.0-rc2, Mathlib pinned in `lean/lake-manifest.json`), prints the axioms of the 168 declarations listed in `lean/LocalCountAudit.lean`, and compares that report with [`evidence/lean-axioms.txt`](evidence/lean-axioms.txt), printing a MATCH line. It was not run on the author's laptop (no Lean install, and the Mathlib cache is several gigabytes). The evidence is GitHub Actions run 50559926815 on commit feb22a4 of `main`, which built every module of the project from source (Mathlib from its binary cache): success, and every listed declaration depends only on `propext`, `Classical.choice` and `Quot.sound`; `evidence/lean-axioms.txt` is that run's axiom report. The workflow fails on any `sorry`, `admit`, `native_decide` or `axiom` declaration in the sources and on any other axiom in the report, and it checks separately, each from its own build target, Theorem 1.9, the decision-tree results, Proposition 5.2, the lattice package and the conditional Theorem 1.2 (`local_count_of_inputs`). A second run on `main`, 50567591990 at commit 96b956a, started without the cache of compiled modules (manual dispatch with `clean`), rebuilt the project in about six minutes and produced the same axiom report line for line. The same checks passed on branch `lean` (runs 50558774072 at 6a7c698 and 50559351415 at 9b20b2e) before it was merged into `main` in merge commit feb22a4. No file under `lean/` has changed since.

What the formalization proves, and the five lattice facts on which its Theorem 1.2 is conditional, are listed in the README and in the paper's section *Formal verification*. The prover's round reports are in [`lean/rounds/`](lean/rounds/).
