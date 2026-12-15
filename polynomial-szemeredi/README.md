## December 15, 2026 preprints

| Manuscript | Status | Zenodo |
| :--- | :--- | :--- |
| *A trace bound for polynomial triples and quantitative joint intersectivity* ([PDF](papers/2026-12-15/triples.pdf), [TeX](papers/2026-12-15/triples.tex)) | Unconditional. It does not use the directional inverse theorem. | [10.5281/zenodo.25223432](https://doi.org/10.5281/zenodo.25223432) |
| *Directions at different scales and quantitative polynomial recurrence*, revised ([PDF](papers/2026-12-15/directions.pdf), [TeX](papers/2026-12-15/directions.tex)) | Unconditional. Revises [`papers/directions.pdf`](papers/directions.pdf) from [10.5281/zenodo.25208411](https://doi.org/10.5281/zenodo.25208411). | [10.5281/zenodo.25223436](https://doi.org/10.5281/zenodo.25223436) |
| *Sampling a corner at polynomial times* ([PDF](papers/2026-12-15/sampling.pdf), [TeX](papers/2026-12-15/sampling.tex)) | **Conditional** on a directional inverse estimate. | [10.5281/zenodo.25223438](https://doi.org/10.5281/zenodo.25223438) |
| *Resampling polynomial correlations of commuting transformations* ([PDF](papers/2026-12-15/anchored.pdf), [TeX](papers/2026-12-15/anchored.tex)) | **Conditional** on a weak directional inverse estimate. | [10.5281/zenodo.25223504](https://doi.org/10.5281/zenodo.25223504) |

These four manuscripts are informal: they are not formalized in Lean, and the earlier Lean suite does not cover them. They were developed with substantial assistance from OpenAI Codex and have not undergone independent peer review. The verification notes below concern the 14 December collection.


# Quantitative Polynomial Szemerédi Theorem and Polarized Complexity

**Author:** Anish Gupta (`0009-0008-8137-7729`)  
**Zenodo DOI (`templates`):** [`10.5281/zenodo.25208246`](https://doi.org/10.5281/zenodo.25208246)  
**Zenodo DOI (`polarized`):** [`10.5281/zenodo.25208353`](https://doi.org/10.5281/zenodo.25208353)  
**Zenodo Archive DOI (full collection):** [`10.5281/zenodo.25208411`](https://doi.org/10.5281/zenodo.25208411)

## Overview

This track establishes:
1. **Full Quantitative Polynomial Szemerédi / Bergelson–Leibman–Lesigne over $\mathbb{Z}$** ([`templates.pdf`](papers/templates.pdf), [`directions.pdf`](papers/directions.pdf)): for any fixed jointly intersective integer-valued polynomials in any number of parameters, sets in $[N]$ avoiding the pattern have density at most $C\exp(-(\log^{(5)} N)^c)$.
2. **Polarized Complexity & Resolution of Complexity Conjectures** ([`polarized.pdf`](papers/polarized.pdf), [`gaps.pdf`](papers/gaps.pdf), [`steps.pdf`](papers/steps.pdf), [`quotients.pdf`](papers/quotients.pdf)): an exact rational-linear-algebra characterization of prime-field true complexity and totally ergodic Host–Kra complexity, a proof of the existence of a finite polynomial progression (via a probabilistic existence lemma requiring $\ge 2^{87}$ positions) separating algebraic/Weyl complexity ($3$) from true/Host–Kra complexity ($4$), sharp step-$2$ ($\frac{3}{2}A$) and global ($<3A$) gap bounds, and a strict step-$h$ hierarchy for every $h \ge 2$.
3. **Positive Lifts & Fixed-Height Bounds for Mixed Progressions** ([`lifting.pdf`](papers/lifting.pdf), [`fibers.pdf`](papers/fibers.pdf)): $\exp(-(\log\log\log N)^c)$ bounds for $x, x+y, x+2y, x+y^2$ and sharp $m \le 2d$ Fourier bounds.

## Manuscripts (`papers/`)

| File | Title | Pages | AI Audit & Lean 4 Status |
| :--- | :--- | :---: | :--- |
| [`templates.pdf`](papers/templates.pdf) ([TeX](papers/templates.tex)) | *Linear templates for polynomial recurrence* | 13 | AI audit by Claude Opus 5.5 ([`lean/AUDIT.md`](lean/AUDIT.md)): **MINOR CLARIFICATIONS**, zero failed steps; elementary algebraic, Lie-restriction, and $E_5$ iteration steps formalized in Lean 4 |
| [`directions.pdf`](papers/directions.pdf) ([TeX](papers/directions.tex)) | *Directions at different scales and quantitative polynomial recurrence* | 19 | Preprint; not yet audited |
| [`polarized.pdf`](papers/polarized.pdf) ([TeX](papers/polarized.tex)) | *What polynomial progressions see: Polarization and true complexity* | 15 | AI audit ([`lean/AUDIT.md`](lean/AUDIT.md)): algebra verified (probabilistic existence requires $\ge 2^{87}$ positions); signed-table identities formalized unconditionally in [`PolarizedCounterexample.lean`](lean/PolySzemeredi/PolarizedCounterexample.lean) |
| [`gaps.pdf`](papers/gaps.pdf) ([TeX](papers/gaps.tex)) | *The sharp cost of the second step: Which polynomial identities can a torus miss?* | 6 | AI audit ([`lean/AUDIT.md`](lean/AUDIT.md)): **SOLID**; Lemma 2.1 ($h=2$) & sharp step-2 bound formalized unconditionally in [`GapsStepTwo.lean`](lean/PolySzemeredi/GapsStepTwo.lean) |
| [`steps.pdf`](papers/steps.pdf) ([TeX](papers/steps.tex)) | *Every step is necessary: Polynomial identities and the action of high vector fields* | 7 | Preprint; not yet audited |
| [`quotients.pdf`](papers/quotients.pdf) ([TeX](papers/quotients.tex)) | *The true complexity of projected polynomial averages* | 14 | Preprint; not yet audited |
| [`lifting.pdf`](papers/lifting.pdf) ([TeX](papers/lifting.tex)) | *Positive lifts for mixed polynomial progressions* | 17 | Preprint; not yet audited |
| [`fibers.pdf`](papers/fibers.pdf) ([TeX](papers/fibers.tex)) | *Displacing a common difference and a sharp Fourier bound for polynomial progressions* | 15 | Preprint; not yet audited |

## Lean 4 Formalization (`lean/`)

Merged into `main` (Lean `v4.28.0`, Mathlib `v4.28.0`, `warningAsError = true`, zero `sorry`/`admit`/`axiom`): **7 modules, 51 `#print axioms` checks** passing `bash lean/scripts/release.sh`. See [`lean/FORMALIZATION.md`](lean/FORMALIZATION.md) and [`lean/AUDIT.md`](lean/AUDIT.md) for the exact scope map. *(AI audits are not human peer review.)*
