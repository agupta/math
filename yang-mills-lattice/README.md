# Four-Dimensional SU(2) Wilson Lattice Gauge Theory

**Author:** Anish Gupta (`0009-0008-8137-7729`)  
**Zenodo Archive DOI (full collection):** [`10.5281/zenodo.25208411`](https://doi.org/10.5281/zenodo.25208411)

> **Scope Disclaimer:** None of the manuscripts in this track prove or claim the Yang–Mills existence and mass gap problem. They prove structural, gauge-fixing, conditional-independence, weak-coupling no-go, and transfer-spectrum theorems for four-dimensional lattice Wilson gauge fields.

## Manuscripts (`papers/`)

| File | Title | Pages | AI Audit (`lean/AUDIT.md`) & Lean 4 Status |
| :--- | :--- | :---: | :--- |
| [`CoulombCubes.pdf`](papers/CoulombCubes.pdf) ([TeX](papers/CoulombCubes.tex)) | *Coulomb gauges on slices and exponential scales in Wilson lattice gauge theory* | 51 | AI audit by Claude Opus 5.5: **MINOR FIXES** (CLMS citation & $a_e \ge 1-CM$ reference); finite gauge/potential comparison lemmas formalized in [`CoulombEstimates.lean`](lean/YangMillsLattice/CoulombEstimates.lean) |
| [`GaussianBridge.pdf`](papers/GaussianBridge.pdf) ([TeX](papers/GaussianBridge.tex)) | *A spacetime gauge at weak coupling for four-dimensional Wilson fields* | 16 | AI audit: **MINOR FIXES** (conditional on `PlaneEntropy` & `CoulombCubes`; variance $2/\beta$ adaptation noted) |
| [`PlaneEntropy.pdf`](papers/PlaneEntropy.pdf) ([TeX](papers/PlaneEntropy.tex)) | *Conditional independence at an infinite slice in Wilson lattice gauge theory* | 20 | AI audit: **MINOR FIXES**; finite-alphabet entropy, Lemma 2.1, & Lemma 5.1 formalized in [`SliceEntropy.lean`](lean/YangMillsLattice/SliceEntropy.lean) |
| [`NeutralMode.pdf`](papers/NeutralMode.pdf) ([TeX](papers/NeutralMode.tex)) | *An exponentially small neutral transfer gap near the fundamental $\mathrm{SU}(2)$ action* | 18 | AI audit: **SOLID** (expository notes only); Schur product, Thm 2.1 exponential separation, & variational transfer-gap bound formalized in [`Kernels.lean`](lean/YangMillsLattice/Kernels.lean) & [`GaussianSuperposition.lean`](lean/YangMillsLattice/GaussianSuperposition.lean) |
| [`WindingTransfer.pdf`](papers/WindingTransfer.pdf) ([TeX](papers/WindingTransfer.tex)) | *The Wilson transfer spectrum from a single four-link path* | 34 | AI audit: **MINOR FIXES** (opposite-edge Lemma 6.1 statement & OS foundations) |

## Lean 4 Formalization (`lean/`)

Merged into `main` (Lean `v4.28.0`, Mathlib `v4.28.0`, `warningAsError = true`, zero `sorry`/`admit`/`axiom`): **5 modules, 47 mathematical theorems (48 total `#print axioms` checks including `scaffold_ok`)** passing `bash lean/scripts/release.sh`. See [`lean/AUDIT.md`](lean/AUDIT.md) for the exact scope and list of unformalized infinite-volume hypotheses. *(AI audits are not human peer review.)*
