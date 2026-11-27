# Scope and checks

The article treats the ordinary relative Dirichlet domain and the canonical upper-form Ginibre diffusion. Its principal statements are in Section 1. The supplement gives the detailed proofs and records where its written treatment differs from a direct formal counterpart.

| Evidence | What it establishes | What it does not establish |
|---|---|---|
| [Lean verification record](https://github.com/matthewrosenzweigwork-max/Riesz-Gases/blob/57334d0b9617a4ae6220813b2405eafc5473b688/Ginibre/Self%20diffusion/docs/VERIFICATION.md) | Scope of the formal build, axiom checks, kernel replay and Comparator | Verification of the prose or identification of an external process without the stated hypotheses |
| [Correspondence table](correspondence.tsv) | Which formal declarations and written arguments the manuscript refers to | A mechanically checked dependency closure or a proof of correspondence for every displayed expression |
| AI review of the written arguments | Recorded source comparisons and review of the manuscript and supplement | Independent human peer review |
| LaTeX build | Reproducible article and supplement with cross-references | Mathematical correctness |

The pinned public Lean comparison is [the equilibrium almost-everywhere theorem](https://github.com/matthewrosenzweigwork-max/Riesz-Gases/blob/57334d0b9617a4ae6220813b2405eafc5473b688/Ginibre/Self%20diffusion/Ginibre/OsadaMatch/HistoricalRefutationAE.lean#L69). Applying it to a process from the literature requires matching the upper form, the corresponding path law and the admissible labeling. This does not establish uniqueness for all weak ISDE solutions, a separate refutation of the static variational identity, or an error in a particular lemma. The noncollapse witness is existential in the label; it does not assert failure for every fixed label. The [scope record](supplement/DEVIATIONS-AND-ERRATA.md) distinguishes these points.

The correspondence table records the manuscript review against its historical Lean snapshot. Its section and line references are not a new extraction from the public build. The public verification record above is specific to the separate code release.

November 27, 2026: First public working-draft snapshot. The article and supplement retain their mathematical statements and proofs; the release adds a working-draft designation and a disclosure of the checks.
