# Literature correspondence

## Scope and evidence

This record accompanies the condensed article and its mathematical supplement.
It covers all **13 bibliography keys cited in their current TeX sources**, as
inspected on 25 November 2026. The mathematical authority is the Lean revision
`61984ae148962589dfd3cd7bf0885fdebd57c502`; the English baseline is
`c580629740c985c5c2122fc9cb8988827d5f8e0c`. Stable statement labels below refer
to that baseline and to their retained supplemental counterparts.

The evidence distinguishes current inspection of a primary text, inspection
of an author manuscript or preprint, publisher metadata or a partial preview,
and checks inherited from the baseline. An inherited check is not described
as a new inspection. A correct bibliography entry does not certify an exact
theorem locator. This is a source-correspondence record, not an independent
referee report, a fresh Lean replay, or a proof that an external publication
satisfies the hypotheses of an internal Lean definition.

The inherited textbook checks are recorded in the frozen baseline's
`Manuscript/SCOPE-AND-CHECKS.md`, §5.6(c), with the later correction in
§5.7 concerning the removed Revuz–Yor citation. Their provenance is
preserved rather than silently replaced by a claim of current access.

The supplement retains the detailed mathematical arguments abbreviated in
the article. Standard results are attributed where used; an inaccessible
printed locator is not used as a new reason to delete a manuscript-specific
argument. The limits of those locator checks remain explicit below.

## Citation inventory

| Bibliography key | Inspected version and verified locator | Verification level and role |
|---|---|---|
| `HKPV2009` | Authors' book manuscript, Sections 4.2 and 4.3.7; Definition 4.2.1, p. 48; Lemma 4.2.6, pp. 52–53; Theorem 4.3.10 and (4.3.10)–(4.3.11), pp. 60–61 | Current primary author text; AMS metadata verified. The separate final AMS typesetting was not compared. Determinantal conventions, uniqueness and Ginibre example. |
| `ShiraiTakahashi2003` | RIMS1368, July 2002: Condition A, p. 3; Remark 6.1 and (6.5), p. 29; Lemma 6.3 and Theorem 6.4, pp. 30–31; Corollary 6.5, p. 31 | Current institutional preprint, visually inspected. Published numbering was not verified. Reduced-Palm determinantal formula. |
| `Diestel2017` | *Graph Theory*, fifth edition, Theorem 3.3.1, p. 67 | Current primary book-text inspection by the manuscript editor. Menger's finite vertex-separation theorem. |
| `Osada1996` | Published article, Theorems 1–2 and Corollary 1, p. 119; Theorem 3 and Remark (3), p. 120; Lemma 2.2 and proof of Theorem 3, pp. 124–125 | Current primary-text inspection. Local closability, quasi-regularity, reversible diffusion and distinct limiting form domains. |
| `Osada2013` | Author-deposited published electronic reprint: Definition 2.1; Theorem 2.3; Lemma 2.1, Corollary 2.1; Section 3 and Appendix A.1 | Current primary reprint, explicitly marked as having different pagination. Quasi-Gibbs construction and closability framework. |
| `Osada2010` | Published article: (2.10)–(2.13), pp. 871–872; Theorems 2.4–2.5, pp. 872–873; (2.24), p. 874; Lemma 5.1, pp. 884–885 | Current primary-text and printed-page inspection. Marked-process association and non-explosion framework; convention limitations recorded below. |
| `Osada2025PTRF` | Published version of record, 48 pages, printed pp. 1325–1372; detailed locators in the comparison below | Current primary-text inspection with selected rendered-page checks, also supported by inherited checks. External process, domain and collapse comparison. |
| `MaRockner1992` | Publisher book/chapter metadata; Chapters IV and V descriptions. Exact cited statements in III §2, IV §§1,3, IV.3.5 and V §1 were not obtained | Partial source access. The inherited chapter citations remain standard-framework attributions, not freshly verified theorem invocations. |
| `FOT2011` | Baseline records a publisher-preview inspection of second-edition §1.3, pp. 16–25, including Theorem 1.3.1 | **Inherited verification only** for that passage. No fresh access to the exact printed statements and no fresh verification of all broad Chapter 1 citations. Closed-form, generator, resolvent and semigroup background. |
| `Kallenberg2021` | Current publisher metadata and Chapter 8 preview, pp. 163–164, which stops before Theorem 8.5. Baseline records a separate preview check of Theorem 1.1 | Partial current access plus inherited Theorem 1.1 check. Theorem 8.5 remains unverified in primary text. Monotone-class and conditional-distribution background. |
| `Kechris1995` | Publisher metadata and front matter; exact Theorem 15.1 not obtained in primary text | Exact-locator check incomplete. Lusin–Souslin attribution; the particular selection and continuation arguments are retained. |
| `KipnisVaradhan1986` | Publisher record and abstract | Contextual verification only. Reversible additive-functional framework; no numbered theorem or limit theorem is imported. |
| `Spohn1987` | Publisher chapter record and preview, pp. 151–152 | Partial primary text. Historical context for the one-dimensional Dyson system, not a planar Ginibre limit theorem. |

The former `RevuzYor1999` citation is absent from the current article and
supplement. Its old access limitation is therefore not an active citation
obligation; the manuscript uses the retained characteristic-function argument.

## Static determinantal and graph arguments

### Hough–Krishnapur–Peres–Virág

Source: [authors' manuscript, Bonn mirror](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Patrik_Ferrari/Lectures/SS12StochProc/gaf_book.pdf);
[AMS publication record](https://doi.org/10.1090/ULECT/051).

Section 4.2 fixes the determinant convention. Lemma 4.2.6 supplies uniqueness
under the stated Hermitian, nonnegative, locally trace-class kernel
hypotheses. Section 4.3.7 gives the finite Ginibre density/kernel and the
infinite projection kernel. **Theorem 4.3.7 is not the Ginibre theorem**;
the relevant theorem is 4.3.10.

The source uses Gaussian reference measure, whereas the article uses
Lebesgue measure and includes the Gaussian half-factors and intensity in
the kernel. The determinant and reference density are converted together.
The article retains the finite determinant/void calculation and the exact
factorial normalizations. The full vague weak convergence is proved in
supplemental `lem:supp-finite-limit` by tightness, factorial-moment bounds,
uniform integrability and count-law uniqueness; it is not inferred solely
from the source's kernel-convergence paragraph. Reduced-Palm computations
remain in `lem:palm-correlations` and the drift lemmas.

### Shirai–Takahashi

Source: [institutional RIMS1368 PDF](https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1368.pdf),
identified by the [RIMS index](https://www.kurims.kyoto-u.ac.jp/preprint/preprint_y2002.html)
and [author's publication list](https://imi.kyushu-u.ac.jp/~shirai/publications.html).
Published DOI: [10.1016/S0022-1236(03)00171-X](https://doi.org/10.1016/S0022-1236(03)00171-X).

The inspected preprint assumes a non-atomic Radon reference on a locally
compact, second-countable space and a nonnegative locally trace-class
contraction kernel in the determinantal case. Its Palm convention removes
the conditioned atoms. Lemma 6.3 gives the correlation quotient; Theorem 6.4
gives the rank-one Schur complement when the diagonal is positive; Corollary
6.5 gives the multipoint version. Their conditioning-point assertions hold
almost everywhere for the relevant intensity/factorial measure.

The main article cites the work generally, without transplanting these
preprint numbers into the published article. Its explicit Ginibre kernel,
translation covariance, unit-disk Campbell disintegration and normalization
select the reduced-Palm law at the origin. An abstract almost-everywhere
Palm theorem alone would not select that prescribed version. Those
arguments remain in the article and supplement.

### Diestel

Source: [fifth-edition text inspected by the editor](https://daiwz.net/course/disc_math/2023/Diestel_Graph_Theory.pdf).

Theorem 3.3.1, p. 67, equates the minimum size of a vertex set separating two
vertex sets in a finite graph with the maximum number of vertex-disjoint
paths between them. The manuscript applies it to the finite graph induced
by good sites. This supplies the small separating set when the desired
number of crossings fails. The subsequent planar rook/king crossing
argument, counting estimate, dependent bad-site bound and cyclic-exchange
energy estimate are additional arguments proved here; they are not
conclusions attributed to Menger's theorem. See `lem:menger-grid` and
the adjoining static lower-bound proof.

## Quasi-Gibbs measures, forms and processes

### Osada 1996

Source: [published PDF](https://link.springer.com/content/pdf/10.1007/BF02099365.pdf),
DOI [10.1007/BF02099365](https://doi.org/10.1007/BF02099365).

Theorem 1 and Corollary 1 assume the paper's closability and local-density/
moment conditions (A.1)–(A.2), and yield a local quasi-regular form and an
associated reversible diffusion. Theorem 2 reduces closability to the
sector/window condition (A.1*). Theorem 3 and Lemma 2.2 distinguish the two
limiting form constructions; their energies agree on the smaller domain.

The present argument verifies its own conditional measures and larger
non-local window cores. It then proves exact equality of the upper graph
with the closure of the stated local core, and an isometric inclusion into
the lower graph. Equality of upper and lower domains is not asserted.
The boundary derivative, zero extension, compatible window gradients and
closure-of-union argument are retained in `lem:lower-closable` and
`lem:upper-id`. The Borel kernel and completed-filtration conventions are
also supplied explicitly, not read into the source theorem.

### Osada 2013

Source: [author-deposited published electronic reprint](https://arxiv.org/pdf/0902.3561),
DOI [10.1214/11-AOP736](https://doi.org/10.1214/11-AOP736).

Definition 2.1, equations (2.6)--(2.9), on p. 7 of the electronic
reprint (arXiv:0902.3561v3), allows a choice of increasing integer radii.
For each retained sector the conditional comparison is almost everywhere
with respect to that retained measure; its comparison constant may
depend on the exterior configuration. Theorem 2.3, reprint p. 10,
establishes the Ginibre case with self-potential |z|^2 and pair
potential -2 log|z-w|. Lemma 2.1 and Corollary 2.1 give the closability/
diffusion framework under their stated hypotheses. The particular
quasi-Gibbs assertion proved in S4 uses every prescribed positive
integer radius R and every sector m >= 0. Its increasing retained
measures converge setwise (indeed in total mass defect), as well as
weakly, to the sector law. For each R,m,k it supplies positive finite
comparison constants uniform in the exterior and total Borel probability
kernels, on all exterior configurations, with the specified normalized
reference replacement on exceptional rows. These are explicit
features of the pinned retained-measure proof, not assertions obtained
by merely quoting Definition 2.1 or Theorem 2.3. The corresponding
Lean endpoints are Ginibre.Dyn.VanQG.ginInf_vanQuasiGibbs and
Ginibre.Dyn.QGDischarge.ginInf_ginibreWindowQG. Rechecked Definition 2.1
and Theorem 2.3 against the rendered reprint on 2026-11-26.

The manuscript's pair-potential convention combines inverse temperature
two with the potential minus the logarithm of distance. On a fixed bounded
sector the Gaussian factor is bounded above and below, so it is absorbed
in the conditional comparison constants. Ordered lifts retain their
factorial normalization, and the Poisson sector factor remains explicit.
The potential comparison constant one is not a conditional-density bound.
The finite cutoffs, limiting retained measures, disintegration and
exceptional-row replacement remain in `lem:finite-qg-bounds` and
`lem:van-qg`; no convergence of the cutoff events themselves is asserted.

### Osada 2010

Source: [published PDF](https://www.jstage.jst.go.jp/article/jmath/62/3/62_3_867/_pdf),
DOI [10.2969/jmsj/06230867](https://doi.org/10.2969/jmsj/06230867).

Theorem 2.4 uses unmarked and marked closability, locally bounded
correlations, zero collision capacity and q.e. forward non-explosion to
identify marked processes on an invariant co-polar set. Theorem 2.5
supplies its intensity-tail criterion. This is the attributed framework.
The actual lifted-row form, the precise ordinary relative domain, Borel
defaults, filtrations and all capacity transfers are established here.

Two printed conventions prevent a literal substitution: (2.24), p. 874,
has twice the particle carré du champ, whereas each of our two derivative
energies has coefficient one half; (5.2) uses a Lebesgue–Palm product where
our Campbell product retains intensity one over pi. The algebraic-core
bijection asserted after (5.5) is not used: our shear transport proves both
closed-graph inclusions by approximation. These are correspondence
limitations, not a claimed new erratum or a refutation of the source's
closed-form conclusion. See `lem:coupled-form-transport` and
`prop:marked-form-id`.

### Ma–Röckner and Fukushima–Oshima–Takeda

Ma–Röckner metadata: [book DOI](https://link.springer.com/book/10.1007/978-3-642-77739-4),
[Chapter IV](https://link.springer.com/chapter/10.1007/978-3-642-77739-4_5),
[Chapter V](https://link.springer.com/chapter/10.1007/978-3-642-77739-4_6).

The inherited supplement cites Ma–Röckner III §2 for capacity,
quasi-continuity and equilibrium potentials; IV §§1,3 and IV.3.5 for
quasi-regularity/process correspondence; and V §1 for continuity. Publisher
descriptions distinguish Chapter V's continuity discussion (§1) from Hunt
processes (§2), but do not verify the exact invoked statements. Osada 1996
cites V.2.13, V.2.15 and V.1.11; that indirect pointer is not a substitute
for inspecting the book. The exact printed-locator limitation remains.

Fukushima–Oshima–Takeda is cited for closed symmetric form/semigroup
correspondence, generator pairing, resolvents, smoothing and form secants.
Only the baseline's recorded §1.3 preview check is inherited; the current
revision does not claim to have reopened the printed theorems. The main
article retains the bounded-resolvent square-root construction and its
exact domain; the supplement retains the full calculations and the
process-specific Hunt, capacity and generator arguments. These standard
framework citations do not certify an unproved identification of domains
or path laws.

## Conditional laws, selection and reversible dynamics

### Kallenberg and Kechris

Kallenberg sources: [book record](https://link.springer.com/book/10.1007/978-3-030-61871-1),
[conditioning chapter](https://link.springer.com/chapter/10.1007/978-3-030-61871-1_9),
[partial preview](https://page-one.springer.com/pdf/preview/10.1007/978-3-030-61871-1_9).
Kechris source: [book record](https://link.springer.com/book/10.1007/978-1-4612-4190-4).

The supplement uses the monotone-class principle and almost-sure
uniqueness/existence of regular conditional distributions on standard
Borel spaces. The Kallenberg Theorem 1.1 check is inherited; the current
Chapter 8 preview ends before Theorem 8.5. That exact statement was not
verified. The article proves the actual equilibrium path-law equality,
countable-generator row uniqueness, Borel modification and explicit
labeled decoder. Their conclusion is almost everywhere under equilibrium;
it is not a q.e. uniqueness theorem.

The Kechris citation attributes the Lusin–Souslin principle for injective
Borel maps between standard Borel spaces. Publisher metadata confirms the
1995 New York edition, but the exact Theorem 15.1 text was not obtained.
The configuration-separation and unique-trace constructions, their Borel
graphs and the rational forward/backward continuation tests remain in
`lem:core-dense` and the atom-continuation lemmas. No fresh exact-locator
verification is claimed from secondary references or a search snippet.

### Kipnis–Varadhan and Spohn

Sources: [Kipnis–Varadhan publisher record](https://link.springer.com/article/10.1007/BF01210789);
[Spohn chapter record](https://link.springer.com/chapter/10.1007/978-1-4684-6347-7_13)
and [preview](https://page-one.springer.com/pdf/preview/10.1007/978-1-4684-6347-7_13).

Kipnis–Varadhan provides historical context for additive functionals of
stationary reversible Markov processes; only its record and abstract were
inspected. Spohn's inspected opening concerns the one-dimensional Dyson
system with reciprocal-distance force. Neither citation is treated as an
exact theorem about the planar Ginibre process.

No functional central limit theorem, ergodicity assertion or martingale
approximation is imported from these sources. The manuscript proves its
own bounded-resolvent representation, variational identity, two-time
covariance integral, forward/backward variance identity and fourth-moment
bound. Its dynamical conclusion is the stated covariance asymptotics and
bounded non-collapse witness.

## Osada 2025: exact comparison with the published conclusion

H. Osada, *Vanishing self-diffusivity in Ginibre interacting Brownian
motions in two dimensions*, Probability Theory and Related Fields 192
(2025), 1325–1372; DOI
[10.1007/s00440-024-01303-2](https://doi.org/10.1007/s00440-024-01303-2).
The repository source is `Sources/Osada-published.pdf`, SHA-256
`6a6d4ef37c0a7812cb14c05642abbc35944f35cd616953f73a00b32392b571f8`.
This is the 2025 article, not the 2010 marked-process paper.

The full version of record was read in the current source audit; rendered
checks included the form-domain bars and perpendicular marks on printed
pp. 1332, 1349, 1353–1354 and 1370. The baseline also records inspection of
the definitions and equations listed below. The external identification
is a mathematical comparison of these passages with the manuscript's
definitions; it is separate from Lean's verification of an internal
source-family instance.

| Published locator | Source content relevant to the comparison | Manuscript correspondence |
|---|---|---|
| Theorem 1.1 and Remark 1.1, p. 1328 | Diffusively rescaled trajectories collapse to the zero path for every fixed label, with convergence in probability over equilibrium initial configurations, tested by bounded continuous path functions and positive thresholds | The precise universal collapse property is the one negated here. Its negation gives an existential label/test/threshold, not failure for each label. |
| (A1)–(A3), Definition 1.1, pp. 1330–1331; (2.2)–(2.11), Lemma 2.2, p. 1340 | Static hypotheses, smooth local/non-local classes, finite-window forms and the local smooth closure defining the upper form | Our local core, reference law and half-gradient energy determine the same upper closure. The lower-domain comparison remains an inclusion with equal energy on the upper domain. |
| (1.12), p. 1331; before and after (1.13), p. 1332; Theorem 1.2, p. 1333 | Selects an upper-form reversible unmarked diffusion and persistently labels its initial atoms under the general hypotheses | Normal starts, Markov identities and semigroup association give the equilibrium interface. Universally measurable rows are first replaced by a Borel version. Continuation uniqueness and measurable initial relabeling identify the labeled law. |
| (1.1), (1.31)–(1.32), pp. 1325 and 1335; (1.3), (1.34); (1.29), (3.22) | Brownian/drift, shift, logarithmic-derivative and Campbell conventions | Standard planar Brownian variance, drift equal to half the logarithmic derivative, opposite shift sign, explicit Campbell intensity and shifted label indexing are all accounted for. |
| (1.33) and following paragraph, p. 1335 | Variational formula with an additional factor one half, initially on a non-local relative class; links that formula to the identified closures | After sign conversion, our ordinary directional coefficient equals twice the source ordinary-domain diagonal coefficient. This comparison is restricted to matching domains. |
| Lemma 3.5(2), (3.30), pp. 1353–1354; Lemma 4.3 | Asserts equality of the relevant ordinary/non-local/perpendicular closures and uses this identification in the vanishing argument | A merely possible difference between domains does not reconcile the complete published conclusions, because the source itself identifies the closures. We do not independently determine an infimum on a genuinely larger domain. |
| Lemma 3.3, (3.11)–(3.15), p. 1349; Lemma 1.1(1), p. 1328; Remark 1.3(2), p. 1333 | Passes from unmarked to marked closures; records singularity of Palm measures of different orders | Convergence in an unmarked norm alone does not imply Campbell graph-norm convergence. The manuscript supplies separate marked approximation estimates. This diagnostic is not a counterexample to every hypothesis of a published lemma. |
| (A4), p. 1332; Lemma 6.2 and preceding paragraph, p. 1370 | Asserts the Ginibre specialization of (A4), referring its proof to `arXiv:2109.14833v3` | That separate preprint was not audited. No independent refutation of (A4) or identification of a uniquely failed historical step is claimed. |

The resulting process comparison uses upper-form association, not
uniqueness among arbitrary weak ISDE solutions. On the common
equilibrium-full continuation event, the published persistent labeling
and the manuscript's labeling agree up to the permitted initial
permutation. The full published universal-collapse conclusion is
therefore incompatible with the manuscript's non-collapse conclusion for
that identified upper-form process. The positive ordinary-domain
infimum alone would not settle a genuinely larger-domain question; the
source's asserted closure equality and the actual process identification
are essential parts of the stated comparison.

The Lean definition
`Ginibre.OsadaMatch.historicalUpperPublishedFamily` in
`Lean/Ginibre/OsadaMatch/HistoricalUpperProcess.lean` has rows equal to the
internal canonical kernel `P`. It verifies an internal instance of the
interface. It does not read or certify the external publication. The
conditional formal endpoints are in `OsadaMatch/PublishedEndpoint.lean`;
the external source comparison is the text above and the retained
`subsec:historical-comparison`.

## Formal regularity boundary

The article's laboratory Campbell identity assumes smooth tag sections.
Its direct Lean declaration is
`Ginibre.Dyn.ProbeGenerator.integral_logDerivative_tagDependent`
(`Lean/Ginibre/Dyn/ProbeGenerator.lean`, declaration beginning at line 200),
whose hypothesis is `ContDiff ℝ ∞` for every residual configuration.

The inherited supplement's `lem:campbell-ibp` states the continuously
differentiable version. Its written proof uses compactly supported tag
integration by parts and countable uniform approximation of the test and
its first derivative; that complete mathematical argument is retained.
The stronger regularity scope is an English extension, not the exact
statement of the cited Lean declaration. The main article uses only the
smooth specialization, which suffices for every later generator probe.

See [DEVIATIONS-AND-ERRATA.md](DEVIATIONS-AND-ERRATA.md) for the corresponding
scope restrictions and the distinction between corrections, convention
differences and unresolved historical questions.
