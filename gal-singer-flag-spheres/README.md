# Gal's Conjecture, Singer Vanishing, and Flag Spheres

**Author:** Anish Gupta (`0009-0008-8137-7729`)  
**Zenodo DOI (flagship `tate-gal-cochains`):** [`10.5281/zenodo.25208164`](https://doi.org/10.5281/zenodo.25208164)  
**Zenodo Archive DOI (full collection):** [`10.5281/zenodo.25208411`](https://doi.org/10.5281/zenodo.25208411)

## Overview

This track proves **Gal's conjecture** ($\gamma_j(X) \ge 0$), the **Charney–Davis conjecture**, and **characteristic-two and $\ell^2$ Singer vanishing** for finite aspherical $\mathbb{F}_2$-Poincaré duality complexes whose fundamental groups embed in right-angled Artin groups (and more generally locally indicable groups admitting Hughes-free division rings), together with link/equator $\gamma$-monotonicity, weighted Singer bounds, Koszul-dual division rings, and a sharp $K_{4,4}$ counterexample to locally-finite piecewise rational representations in the weighted Atiyah problem.

## Manuscripts (`papers/`)

| File | Title | Pages | AI Audit & Lean 4 Status |
| :--- | :--- | :---: | :--- |
| [`tate-gal-cochains.pdf`](papers/tate-gal-cochains.pdf) ([TeX](papers/tate-gal-cochains.tex)) | *Tate squares, Singer vanishing and Gal's conjecture* | 11 | AI audit by Claude Opus 5.5 ([`lean/AUDIT.md`](lean/AUDIT.md)): **MINOR CLARIFICATIONS**, zero logical gaps found; algebraic/combinatorial core formalized in Lean 4 |
| [`gamma-positivity.pdf`](papers/gamma-positivity.pdf) ([TeX](papers/gamma-positivity.tex)) | *Gamma positivity for flag spheres, links and equators* | 29 | Link & equator algebraic cores formalized in [`LinkGamma.lean`](lean/GalSinger/LinkGamma.lean); full prose audit pending |
| [`hughes-singer.pdf`](papers/hughes-singer.pdf) ([TeX](papers/hughes-singer.tex)) | *Hughes-free division rings, integral lifts and Singer vanishing* | 12 | Preprint; not yet audited |
| [`weighted-counterexample.pdf`](papers/weighted-counterexample.pdf) ([TeX](papers/weighted-counterexample.tex)) | *Infinitely many pieces for a weighted Atiyah kernel* | 6 | AI audit ([`lean/AUDIT.md`](lean/AUDIT.md)): Thm 1.1 & proofs verified (1 minor error W1 in an informal remark); closed-form piece structure formalized in [`WeightedCounterexample.lean`](lean/GalSinger/WeightedCounterexample.lean) |
| [`weighted-singer.pdf`](papers/weighted-singer.pdf) ([TeX](papers/weighted-singer.tex)) | *Coupling the weights in right-angled Singer vanishing* | 4 | Preprint; not yet audited |
| [`weighted-atiyah.pdf`](papers/weighted-atiyah.pdf) ([TeX](papers/weighted-atiyah.tex)) | *Free conjugation and weighted Atiyah ranks* | 6 | Preprint; not yet audited |
| [`koszul-division.pdf`](papers/koszul-division.pdf) ([TeX](papers/koszul-division.tex)) | *Division rings for Koszul duals of flag face rings* | 11 | Preprint; not yet audited |
| [`flag-gamma-two.pdf`](papers/flag-gamma-two.pdf) ([TeX](papers/flag-gamma-two.tex)) | *The second $\gamma$ coefficient of flag spheres: Face differences and equality* | 17 | Preprint; not yet audited |

## Lean 4 Formalization (`lean/`)

Merged into `main` (Lean `v4.28.0`, Mathlib `v4.28.0`, `warningAsError = true`, zero `sorry`/`admit`/`axiom`): **9 modules, 41 `#print axioms` checks** passing `bash lean/scripts/release.sh`. See [`lean/AUDIT.md`](lean/AUDIT.md) for the exact per-step formalization table. *(AI audits are not human peer review.)*
