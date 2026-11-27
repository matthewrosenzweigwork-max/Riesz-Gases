# Verification

The checks cover the positive self-diffusion result and noncollapse for the pinned Ginibre law, the stated upper-form comparison, and the three fluctuation results listed in the README. See [Scope and correspondence](ERRATA-AND-DEVIATIONS.md) for the hypotheses and exclusions.

| Check | Result | Scope |
| --- | --- | --- |
| Isolated build of the release sources (23 November 2026) | Passed | No project build artifacts at the start. External dependencies and their compiled artifacts were reused at the manifest revisions. |
| Endpoint axiom audit (23 November 2026) | Passed | All ten declarations in [the audit](../checks/Axioms.lean) depend only on `propext`, `Classical.choice`, and `Quot.sound`. |
| Lean kernel replay (21 November 2026) | Passed | All 336 project modules in the dependency closure of the checked statements, in the verified source tree. |
| Lake Comparator (21 November 2026) | Passed | Three separate checks: core results, fluctuation results, and upper-form comparison. The Challenge statements were written from the named specifications, independently reviewed, and compared with the solutions. Both the Lean default kernel and Nanoda accepted the solutions. |

The 336 checked project modules have the same Lean code outside comments as the verification sources and use the same dependency pins. The release’s top-level `Ginibre.lean` imports exactly those modules. Its isolated build and axiom audit were run after the comment cleanup. The replay and Comparator were run on the corresponding verification sources, not repeated on the documentation-only release revision. The challenge harnesses and their working logs are not part of this source release.

These checks establish the formal results at their stated Lean types. They do not verify the expository prose or remove the assumptions on an externally specified path law.
