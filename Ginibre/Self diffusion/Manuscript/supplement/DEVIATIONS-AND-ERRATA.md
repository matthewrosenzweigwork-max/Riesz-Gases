# Deviations, corrections and limits of the comparison

## What this record certifies

This document distinguishes changes made for condensation, mathematical
convention differences, inherited statement limitations, and questions
about the published literature. It accompanies the article and complete
supplement prepared from Lean revision
`61984ae148962589dfd3cd7bf0885fdebd57c502` and English baseline
`c580629740c985c5c2122fc9cb8988827d5f8e0c`.

It does **not** announce a newly isolated erratum in Osada (2010) or a
uniquely failed lemma in Osada (2025). The incompatibility of complete
published and manuscript conclusions is stated precisely below; that
conclusion is different from diagnosing the location of a historical
error. Source inspection is documented in
[LITERATURE-CORRESPONDENCE.md](LITERATURE-CORRESPONDENCE.md).

## Condensation and retained mathematics

The main article consolidates smaller statement/proof packets and moves
technical details to the separately compiled supplement. The original
mathematical arguments are retained there under their stable labels.
Supplemental references in the article use the S-prefixed numbering.
The condensation does not replace the marked-process identification,
ordinary-domain projection, branch-survival argument or fixed-label
transfer by a citation to a superficially similar theorem.

The additional supplemental `lem:supp-finite-limit` writes out the
compactness and factorial-moment uniqueness argument behind the full
finite-volume limit. This resolves a citation-scope issue: the inspected
Ginibre example in HKPV supplies kernels and their projection limit, but
is not itself the precise configuration-law convergence theorem needed
here. The added proof does not import a different determinantal limit
theorem.

| Boundary protected by the revision | Exact mathematical content retained |
|---|---|
| Upper and lower forms | The upper form is the exact graph closure of the stated finite-energy local core. Its graph embeds isometrically in the lower graph. Equality of the two domains is not claimed. Non-local window closability uses energy finiteness in the window, not an unmentioned global-energy hypothesis. |
| Quasi-Gibbs conditioning | Osada (2013), Definition 2.1 and Theorem 2.3 (electronic reprint pp. 7, 10), use an available sequence of integer radii and an almost-everywhere conditional comparison with exterior-dependent constants. S4 constructs retained measures for each prescribed positive integer radius and every sector, proves monotone setwise and weak exhaustion, and supplies uniform-in-exterior constants for each retained sector and everywhere-defined Borel kernels. The auxiliary potential comparison constant is distinct from conditional-density constants; the difference is an adaptation, not an erratum. |
| Capacity and association | Quasi-continuous transition representatives support q.e. competitor uniqueness. The weaker equilibrium interface yields only equilibrium-a.e. row identification. A full-measure set is not silently promoted to a co-polar set. |
| Particle continuation | Forward and backward continuation have separate uses. Their countable intersection gives the stated equilibrium non-entry/non-explosion event. A global-default path lift is Borel but is not asserted raw-adapted; stopped-path causal representatives supply the needed filtration statements. |
| Killed occurrence estimate | The actual killed rows, weighted exit bound, close-pair masks, bounded local-core representatives, derivative arrays and logarithmic exhaustion remain. Limit passage uses finite subprobability rows, not finite total Campbell mass. |
| Marked form and relative form | Both closed-graph shear approximations, cutoff-supported isolation sheets, both marked-form inclusions, clipped local-span approximation and positive-time actual-row quasi-continuity remain. The environment semigroup is identified on the ordinary relative domain by the weighted resolvent argument. |
| Infinite Campbell measure | Strong continuity is obtained from scalar pairings on integrable compact-tag tests. Count cutoffs are used with their integrated derivative bounds. No step assumes that the whole Campbell measure is finite. |
| Integrated drift control | Expected drift integrability is established by the counted-window identity. Stopped cutoff-error primitives are controlled by a space-time Campbell sum and stationarity; the bound is integrated before the cutoff and stopping limits are removed. Almost-sure integrability alone is not substituted for finite expected integrals. |
| Reversal and covariance | Reversal is equality in law of finite segments. Forward and backward Brownian decompositions produce the variance identity and fourth moments; no pathwise reversal identification or independent functional limit theorem is asserted. |
| Fixed labels | The initial-window count is retained as an integrable dominator. Random initial relabeling is reduced to finitely many labels before its tail is removed. The contradiction yields an existential fixed label, bounded continuous test and positive threshold for each admissible realization/labeling. |

These protections describe the mathematical scope of the completed text;
they are not claims that every corresponding issue was an error in the
published literature.

## Inherited continuously differentiable Campbell identity

There is one explicit regularity distinction between a retained English
statement and its direct Lean declaration. Supplemental
`lem:campbell-ibp` allows tag sections of class C1, with common compact tag
support and integrability of the derivative and drift-weighted test. The
direct declaration
`Ginibre.Dyn.ProbeGenerator.integral_logDerivative_tagDependent` requires
`ContDiff ℝ ∞`, namely smooth tag sections.

The article states the smooth version. Every subsequent exponential-probe
generator application lies in that class. The supplement preserves the
baseline C1 statement and its full written argument: compact tag
integration by parts, extension in the residual variable by a determining
class, and a countable uniform approximation of the function and its first
derivative. This is a mathematically argued extension in English; it is
not described as a theorem formally checked with the weaker C1
hypothesis. No Lean source was changed to conceal or eliminate this
distinction.

## Convention differences

The following are changes of convention or restrictions of scope. They
are not, by themselves, errata.

| Item | Present convention | Source correspondence and consequence |
|---|---|---|
| Ginibre reference measure | Lebesgue-reference kernel, intensity one over pi | HKPV's Gaussian reference measure is absorbed into the two kernel half-factors. Factorial measures, not bare kernels, are compared. |
| Reduced Palm measure | The selected atom is removed | The inspected Shirai–Takahashi preprint uses this convention. Its a.e. conditional identification alone does not choose the law at zero; the explicit Ginibre construction does. |
| Campbell measure | Recentered measure is `(π⁻¹ Lebesgue) ⊗ μ₀` | The unit disk has mass one. Omitting the intensity would change the counted-window and rooted-law normalizations. |
| Spatial shifts | `τₐ` moves every atom by `+a` | Osada uses the opposite shift. The shift derivative changes sign and the corrector changes to its negative; the infimum is unchanged after this conversion. |
| Variational coefficient | Free planar Brownian motion has `d = 1`; covariance rate is `d I₂`; mean-square displacement rate is `2d` | On the matching ordinary domain, the coefficient is twice the diagonal coefficient in Osada (2025), (1.33). The comparison is not asserted across unequal domains. |
| ISDE drift | The drift equals one half of the logarithmic derivative | This matches unit-variance Brownian coordinates and the interaction coefficient used in the article. A logarithmic derivative is not inserted as the drift without its factor. |
| Label indexing | Labels start at zero | The cited published convention starts at one. This deterministic shift of indices does not change a universal fixed-label claim. |
| Graph and form norms | The gradient graph norm and the form norm differ by the factor in the energy | Both norm formulas and the constants used in the weighted solve are kept explicit; equivalence is not confused with literal equality. |

For Osada (2010), the printed coupled expression (2.24), p. 874, and the
algebraic-core statement after (5.5), p. 885, are recorded as
**source-correspondence limitations**. The present proof fixes its own
energy normalization and proves approximation in both directions after
shearing. No new theorem about failure of the author's full closed-form
construction is inferred from a tensor-core diagnostic or a printed
coefficient difference.

## Osada 2025: incompatibility without a pinpoint diagnosis

The version of record is identified by DOI
[10.1007/s00440-024-01303-2](https://doi.org/10.1007/s00440-024-01303-2)
and the source hash in `LITERATURE-CORRESPONDENCE.md`. The comparison has
four logically separate parts.

1. **Process identification.** The source selects the upper-form
   reversible unmarked diffusion immediately before (1.13), p. 1332;
   Lemma 2.2, p. 1340, identifies the local smooth closure; (1.12), the
   discussion after (1.13), and Theorem 1.2 give persistent labeling.
   The present exact upper-core identity, Borel modification theorem,
   equilibrium association theorem and continuation uniqueness identify
   this process and its admissible relabelings. No uniqueness among all
   weak ISDE solutions is invoked.
2. **Normalization.** Opposite shifts, corrector sign, the factor in
   (1.33), Campbell intensity and label indexing are converted explicitly.
   A positive ordinary-domain coefficient cannot be reconciled with a
   zero coefficient on that same domain by these convention changes.
3. **Domains.** A positive infimum over one domain does not in isolation
   exclude a zero infimum over a genuinely larger domain. However, the
   paragraph after (1.33), p. 1335, and Lemma 3.5(2), (3.30),
   pp. 1353–1354, identify the relevant closures in the source's argument.
   Thus a possible domain distinction does not reconcile its complete
   asserted conclusions. The present work does not separately calculate
   an infimum on a genuinely larger non-local or perpendicular domain.
4. **Quantifiers.** Theorem 1.1 and Remark 1.1, p. 1328, assert collapse
   for every fixed label in initial-law probability. The bounded rooted
   witness and integrable initial-window transfer negate this universal
   assertion for the identified process. For each admissible process and
   labeling the resulting witness label/test/threshold is existential;
   it is not a claim of failure for each fixed label individually.

The manuscript's conclusion and the complete published collapse
conclusion are incompatible for the identified upper-form diffusion.
This statement does not isolate which historical assumption or lemma
must fail.

The discussion of Lemma 3.3, p. 1349, explains why convergence under the
unmarked measure alone is insufficient for graph-norm convergence under
the Campbell measure. Mutual singularity supplies a general obstruction
to transferring a norm estimate without additional hypotheses. It does
not produce a counterexample satisfying all the smoothness, domain and
structural hypotheses of Lemma 3.3 or Lemma 3.5. Accordingly the
manuscript supplies its own marked approximation estimates and treats
the source comparison as a diagnostic, not a proved isolated erratum.

The source's Lemma 6.2, p. 1370, refers the Ginibre verification of (A4)
to `arXiv:2109.14833v3`. That separate preprint has not been audited in
this revision. **No independent refutation of (A4) is claimed.**

Finally, the internal Lean object
`Ginibre.OsadaMatch.historicalUpperPublishedFamily` is built from the
canonical kernel `P`. Its name does not formally certify the external
publication. The formal conditional theorem and the textual-mathematical
source identification remain separate pieces of evidence.

## Remaining source-access limitations

| Source or locator | Recorded limitation | Effect on the deliverable |
|---|---|---|
| Ma–Röckner III §2, IV §§1,3, IV.3.5 and V §1 | Exact primary printed statements were not obtained | Chapter references are retained with this caveat; no fresh theorem-level primary verification is claimed. The actual capacity, filtration and process-identification arguments remain. |
| Fukushima–Oshima–Takeda Chapter 1 / §1.3 | A prior §1.3 preview check is inherited; this revision did not freshly inspect every cited printed statement | The bounded-resolvent construction and its exact domain are written out. The record does not promote inherited verification to a new audit. |
| Kallenberg Theorem 8.5 | Current preview stops before the theorem | Exact primary hypothesis verification remains incomplete. Actual row uniqueness and Borel modification are proved with countable generators. Theorem 1.1 has inherited, not newly claimed, preview verification. |
| Kechris Theorem 15.1 | Metadata and front matter obtained; exact statement inaccessible | General selection attribution remains. The particular Borel constructions and uniqueness arguments are retained. |
| HKPV final typeset edition | Authors' manuscript inspected, not separately certified byte-identical to the AMS edition | Exact inspected locators and reference-measure conventions are given. The full finite-law limit is proved separately. |
| Shirai–Takahashi final theorem numbering | Institutional preprint inspected; final published text not obtained | Only general published attribution is used. Exact preprint locators are explicitly identified as such, and the a.e. Palm limitation is preserved. |
| Kipnis–Varadhan full paper and Spohn full chapter | Current access was abstract/metadata or opening preview | Contextual citations only; no imported invariance principle or planar Ginibre theorem. |

These are limitations of source access or correspondence, not newly
established mathematical errata. The archived baseline and current
inspection records are not rewritten to imply that unavailable material
was checked.

## Non-claims

The deliverable establishes the precise variational bounds, covariance
asymptotics, moment bounds, process association and bounded non-collapse
witness stated in the article. It does not add a functional central limit
theorem, universal weak-ISDE uniqueness, upper/lower domain equality,
pointwise-in-time convergence of every cutoff drift, a separate verdict
on (A4), or a uniquely failed historical lemma. This documentation does
not claim a new Lean compilation or expand the scope of inherited replay
evidence.
