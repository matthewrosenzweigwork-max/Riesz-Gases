# Scope and correspondence

The comparison source is Hirofumi Osada, *Vanishing self-diffusivity in
Ginibre interacting Brownian motions in two dimensions*, Probability Theory
and Related Fields 192 (2025), 1325–1372,
[doi:10.1007/s00440-024-01303-2](https://doi.org/10.1007/s00440-024-01303-2).

The formal comparison concerns the labelled path-collapse claim of Theorem
1.1 and Remark 1.1 and the upper Dirichlet form in (2.11). The pinned labelled
law satisfies the negation of that claim without an external path-law
assumption. For properly associated competitors, Lean proves equality of the
unlabelled rows on a common quasi-everywhere good set. Under the weaker
`VanUpperAssoc R` hypothesis, Lean proves equality of the unlabelled rows for
Ginibre-equilibrium almost every initial configuration. Applying this latter
comparison to the published quasi-everywhere family uses a measurable
version obtained by modifying it on a Ginibre-equilibrium null set. The
labelled comparison requires the corresponding admissible path lift. The
ISDE is understood in the sense specified by (1.31)–(1.32).
The result does not assert uniqueness for all weak ISDE solutions or address
the separate static assertion `α[μGin] = 0` or Lemma 4.4 of the preprint.

The broader development proves `1/2 ≤ d ≤ 755801602297011 / 10^15` for the
scalar diffusion coefficient `d`. Neither that arithmetic certificate nor
the sharper enclosure is included in this release. Stronger identification
of candidate path laws is also outside the release scope.

## Deviations and exclusions

- The mixed-density and force-spectrum results include additional assertions. The exported ergodic averages are in integer time.
- The weak correction is uniform over all unit directions, with shared constants.
- The clock result uses real scaling parameters and the stationary Palm law. The time change is taken with respect to the right-continuous completed filtration. The no-tight-subsequence conclusion holds along every sequence of times tending to infinity. The separate exports for the weak correction and clock results do not assert that their constants are the same.
- Arbitrary-precision and all-coefficient computation results are not included.

This record describes correspondence and scope. It does not list an erratum to the cited paper.
