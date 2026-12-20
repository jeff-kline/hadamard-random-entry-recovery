# Audit record

This directory is the published record of the reviews of the paper and of its Lean formalization. All reviews were made by AI models in separate processes; none is independent human expert review. Findings, verdicts and numbers are as the reviewers reported them. Before publication, local paths, references to the author's private working notes and private repositories, and process remarks were removed or replaced by neutral wording; no technical finding was changed.

- [`reports/writing-log.md`](reports/writing-log.md): the author's log of every change to the paper and README, with the finding or decision behind it.
- `reports/r1-manuscript/` to `reports/r8-dtd/`: the manuscript review rounds, each with a ledger of findings and dispositions and, where it was frozen, the SHA-256 digests of its inputs (`inputs.sha256`). Rounds r2 and r7 were examinations by a second model family (OpenAI Codex); r7 was a two-stage blind examination of the whole paper.
- `reports/second-application/` and `reports/l4-schedule/`: the examination of the decision-tree application and of the stage schedule used in the Lean proof of Theorem 4.1.
- [`reports/late-statements-2026-12-20.md`](reports/late-statements-2026-12-20.md): a cold check of the sentences added after the last end-to-end review (abstract, *Formal verification*, README), with its fixes recorded in the writing log.
- `prior-art/` and [`reports/p1-rescan-2026-12-20.md`](reports/p1-rescan-2026-12-20.md): the prior-art searches and the rescan before release.
- `lean/`: the Lean ledger (rounds, CI runs, validations), the statement-fidelity reviews of each formal statement against the paper, the map from the five lattice facts to the paper, and the scripts of the final review of those facts.

The reviews refer to their inputs by the paths they had at review time (for example `audit/r4-adaptive/...`); the published copies are under `audit/reports/`. Frozen copies of the manuscript, frozen third-party texts, review prompts, plans and the author's private working notes are not published. The inputs are identified by their SHA-256 digests in the `inputs.sha256` files; private working notes appear there as `private-notes/<n>.md`.
