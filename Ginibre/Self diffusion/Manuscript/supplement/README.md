# Supplement to the condensed Ginibre article

The companion article is `../pdfs/main.pdf`, with entry point `../tex/main.tex`.
The independently compilable supplement is `supplement.pdf`, with entry point
`tex/supplement.tex`. Its sections and mathematical labels carry an **S** prefix
in print. The source labels themselves are preserved, so an article reference
such as `\suppref{lem:weighted-projection}` resolves to the exact numbered
supplementary lemma. The article and supplement use independent counters.

## Reading the mathematical argument

| Article component | Detailed supplementary destination | What the supplement adds |
|---|---|---|
| Definitions, three main theorems and historical comparison | S1, `part1_opening.tex` | Exact original definitions and statements, eleven principal propositions and complete clause-by-clause deduction |
| Cyclic exchange and positivity | S2, `sec2_static_lower.tex` | Complete reference estimates, measurable representatives, finite/infinite transport details and constants table |
| Isotropy and Gaussian trial | S3, `sec3_isotropy_upper.tex` | Full covariance, cutoff differentiation, Palm linear-statistic and Gaussian-moment calculations |
| Quasi-Gibbs construction and upper/lower graphs | S4, `sec4_upper_lower_forms.tex` | Exterior pole bounds, retained measures, conditional versions, fiber uniqueness, both closability arguments and graph identification |
| Hunt realization and persistent paths | S5, `sec5_hunt_noncollision.tex` | Nests, capacities, filtration conventions, Borel continuation and forward/backward survival |
| Marked and ordinary relative processes | S6, `sec6_coupled_rooted.tex` | Causal lift, infinite-Campbell strong continuity, supported sheet isometries, both marked-form inclusions, counted law and weighted projection |
| Drift, Brownian family and variance | S7, `sec7_sde_variance.tex` | Chart localization, occupation bounds, raw driver representative, bounded-resolvent construction and full spectral calculations |
| Equilibrium identification and non-collapse | S8, `sec8_identification_noncollapse.tex` | Borel row versions, decoder, arbitrary labeling, expected rowwise drift, outer probabilities and window-tail transfer |
| Finite-volume convergence used in Article Section 2 | S9, `finite_limit.tex`, `lem:supp-finite-limit` | Explicit pinned tightness–factorial-moment–uniqueness proof; no general kernel paragraph is treated as a substitute for this limit theorem |

S1–S8 and `tex/macros.tex` are byte-identical copies of the audited reference
sources at manuscript commit `c580629740c985c5c2122fc9cb8988827d5f8e0c`.
Only the supplementary entry point supplies new numbering, navigation and
minor spacing accommodations for the longer S-prefixed references. Font size,
paper size and margins remain those of the reference article. S9 is a new
exposition of an existing proof at the authoritative Lean pin
`61984ae148962589dfd3cd7bf0885fdebd57c502`.

The article's smooth tag-test convention is the precise formalized version of
the Campbell integration-by-parts formula. The unchanged reference S7 also
states a continuously differentiable variant; its relation to the directly
formalized class is recorded in `DEVIATIONS-AND-ERRATA.md` under
“Inherited continuously differentiable Campbell identity.” Source versions
and unverified textbook locators are distinguished in the literature record.

## Correspondence and omissions

- `LITERATURE-CORRESPONDENCE.md`: all 13 cited works, exact inspected versions,
  verified locators, hypotheses, adaptations, Lean anchors and access limits.
- `DEVIATIONS-AND-ERRATA.md`: normalization, domain and exceptional-set changes;
  demonstrated historical incompatibility is separated from any unproved
  diagnosis of a particular historical proof step.
- [Manuscript–Lean correspondence](../correspondence.tsv) and [scope and checks](../SCOPE.md).

## Build

From the `Manuscript/` directory, run `bash build.sh`. A normal TeX Live
installation with `latexmk`, BibTeX, AMSart, CM-Super and the packages in the
preambles suffices. The script builds the supplement first, then the article,
because the article reads the supplementary `.aux` file through `xr-hyper`.
It copies the finished PDFs to their canonical delivery paths. To build the
supplement alone, run from this directory:

```bash
cd tex
latexmk -pdf -g -interaction=nonstopmode -halt-on-error -outdir=../build supplement.tex
```

Keep the directory structure when using cross-document PDF links. The article
at `Manuscript/pdfs/main.pdf` links to `../supplement/supplement.pdf`; its printed
supplementary numbers remain usable even in a viewer that disables local links.
Neither compilation nor cross-reference resolution executes Lean.
