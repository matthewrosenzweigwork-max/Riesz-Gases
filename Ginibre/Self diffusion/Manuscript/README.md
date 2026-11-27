# Ginibre self-diffusion: public working manuscript

- [Article PDF](pdfs/main.pdf) · [LaTeX source](tex/main.tex)
- [Proof supplement PDF](supplement/supplement.pdf) · [LaTeX source](supplement/tex/supplement.tex)
- [Manuscript–Lean correspondence](correspondence.tsv) · [Scope and checks](SCOPE.md)
- [Literature correspondence](supplement/LITERATURE-CORRESPONDENCE.md) · [Deviations and errata](supplement/DEVIATIONS-AND-ERRATA.md)

AI agents wrote this working manuscript from a Lean development. The Lean kernel checked the formal proofs; AI reviewers compared statements with Lean declarations and reviewed the written arguments. The manuscript itself is not machine-checked or independently human-refereed.

The [Lean source release](https://github.com/matthewrosenzweigwork-max/Riesz-Gases/tree/57334d0b9617a4ae6220813b2405eafc5473b688/Ginibre/Self%20diffusion) has a [separate verification record](https://github.com/matthewrosenzweigwork-max/Riesz-Gases/blob/57334d0b9617a4ae6220813b2405eafc5473b688/Ginibre/Self%20diffusion/docs/VERIFICATION.md). The manuscript's source comparison with Osada is a written argument. The formal comparison theorem has an explicit upper-form association premise and requires an admissible label lift.

Build from this directory with `bash build.sh` (TeX Live with LaTeXmk and BibTeX). The script builds the supplement before the article to resolve the article's supplementary references.

The Apache-2.0 notice on the Lean code and its documentation does not license this manuscript or supplement. No separate manuscript license is granted here.
