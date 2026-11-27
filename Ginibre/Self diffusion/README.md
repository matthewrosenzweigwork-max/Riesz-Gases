# Self-diffusion for Ginibre interacting Brownian motion

This Lean development studies the tagged particle of the infinite planar
Ginibre interacting Brownian motion at inverse temperature 2. It constructs a
strictly positive self-diffusion coefficient for the stationary reduced-Palm
tagged law. It also compares the diffusive scaling of the labelled process
with the path-collapse statement of [Osada, Theorem 1.1 and Remark
1.1](https://doi.org/10.1007/s00440-024-01303-2).

## Main declarations

| Result | Lean declaration |
| --- | --- |
| Positive self-diffusion and noncollapse for the pinned laws | `Ginibre.Dyn.T6Final.ginInf_T6_short` |
| Negation of path collapse for the pinned labelled law | `Ginibre.Dyn.T6Final.ginInf_not_publishedCollapse_pinned` |
| Pinned upper-form construction and comparison for properly associated competitors | `Ginibre.OsadaMatch.ginInf_OMH_candidate` |
| Equilibrium almost-everywhere comparison for associated continuous path kernels | `Ginibre.OsadaMatch.ginInf_OMH_candidate_ae` |
| Tagged diffusion limit and exact mean-square-displacement formula | `Ginibre.Fluct.T1End.ginInf_FLT1`, `Ginibre.Fluct.T1End.ginInf_exactMSD` |
| Offset and weak correction | `Ginibre.Fluct.T2.ginInf_T2` |
| Clock fluctuations and Brownian comparison | `Ginibre.Fluct.T3.ginInf_T3` |

Lean proves that the diffusively rescaled tagged paths of the pinned labelled
process do not collapse to zero in the sense of Osada's Theorem 1.1 and
Remark 1.1. To compare an externally specified process with the pinned one,
the development uses an upper-form association condition. For a continuous
unlabelled path kernel satisfying `VanUpperAssoc R`, the unlabelled path laws
agree with the pinned laws for Ginibre-equilibrium almost every initial
configuration. Noncollapse then holds for any admissible labelling whose
conditional path laws agree almost everywhere with the corresponding path
lift. This does not identify arbitrary weak solutions of the
infinite-dimensional SDE. See [scope and deviations](docs/ERRATA-AND-DEVIATIONS.md).

## Build and audit

The project uses Lean 4.34.1 and Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The Lake manifest pins the
transitive dependencies. From the umbrella repository root, with `elan`
installed:

```sh
cd 'Ginibre/Self diffusion'
lake exe cache get
lake build
lake env lean checks/Axioms.lean
```

The axiom audit reports dependencies on Lean's standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Verification and scope

See the [verification summary](docs/VERIFICATION.md) for the isolated build,
axiom audit, independent kernel replay, and three scoped Comparator checks.
The [scope and deviations record](docs/ERRATA-AND-DEVIATIONS.md) explains the
comparison with the published theorem and the limits of the fluctuation results.

## License and citation

The original Lean code and repository documentation in this directory are
licensed under [Apache-2.0](LICENSE). Dependencies keep their own licenses.
To cite the formalization, use its title, *Self-diffusion for Ginibre
interacting Brownian motion*, and the permanent GitHub link to the revision
you used.
