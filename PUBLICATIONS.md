# Mathematics preprints and formalizations

**Anish Gupta** · Independent researcher · ORCID [0009-0008-8137-7729](https://orcid.org/0009-0008-8137-7729) · `ag2269@cantab.ac.uk`

This repository collects my preprints, LaTeX sources, Lean 4 formalizations and verification code. Each subdirectory is self-contained; run project commands from inside it. Every manuscript listed has a public timestamp (Zenodo DOI or arXiv identifier) given below.

**Status.** None of these manuscripts has undergone peer review. They were developed with substantial assistance from AI systems; each project README states the extent. Formalization status is reported per result. "Formalized" means the stated theorems are checked by the Lean 4 kernel using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). "Partially formalized" means that only the listed components are checked, or that external results enter as explicit hypotheses. "Conditional" means the main conclusions assume a statement that the manuscript does not prove.

## arXiv preprints

- [The quantitative structure of approximate groups](https://arxiv.org/abs/2612.19666) (v2; v1 was titled *An effective local structure theorem for approximate groups*) — [PDF](effective-approximate-groups/effective-approximate-groups.pdf) · [source and Lean 4](effective-approximate-groups/)
- [Edges of the uniform random forest of $K_n$ are pairwise negatively correlated for every $n$](https://arxiv.org/abs/2609.26134)
- [A rate for the average vacancy of uniformly random matchings in linear hypergraphs](https://arxiv.org/abs/2609.26133)
- [Pairwise edge correlations in random minimum spanning trees](https://arxiv.org/abs/2608.06816)
- [Tuza’s conjecture for graphs of maximum degree at most seven](https://arxiv.org/abs/2608.06538)
- [Balance constants, majority cycles and the Gold Partition Conjecture through fourteen elements](https://arxiv.org/abs/2607.23926)

## Preprints archived on 15 December 2026

| Manuscript | Directory | Zenodo | Status |
| :--- | :--- | :--- | :--- |
| *Log-squared and stretched-exponential one-radius growth gaps for finitely generated groups* ([PDF](gromov-growth-gap/gromov-growth-gap.pdf)) | [`gromov-growth-gap/`](gromov-growth-gap/) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25223354.svg)](https://doi.org/10.5281/zenodo.25223354) | Unconditional. Formalized in Lean 4 (v4.36.0): 343 modules, 4,926 audited declarations. |
| *A trace bound for polynomial triples and quantitative joint intersectivity* ([PDF](polynomial-szemeredi/papers/2026-12-15/triples.pdf)) | [`polynomial-szemeredi/`](polynomial-szemeredi/) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25223432.svg)](https://doi.org/10.5281/zenodo.25223432) | Unconditional. Informal. |
| *Directions at different scales and quantitative polynomial recurrence* (revised, [PDF](polynomial-szemeredi/papers/2026-12-15/directions.pdf)) | [`polynomial-szemeredi/`](polynomial-szemeredi/) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25223436.svg)](https://doi.org/10.5281/zenodo.25223436) | Unconditional. Informal. Revises the version in [10.5281/zenodo.25208411](https://doi.org/10.5281/zenodo.25208411). |
| *Sampling a corner at polynomial times* ([PDF](polynomial-szemeredi/papers/2026-12-15/sampling.pdf)) | [`polynomial-szemeredi/`](polynomial-szemeredi/) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25223438.svg)](https://doi.org/10.5281/zenodo.25223438) | **Conditional** on a directional inverse estimate. Informal. |
| *Resampling polynomial correlations of commuting transformations* ([PDF](polynomial-szemeredi/papers/2026-12-15/anchored.pdf)) | [`polynomial-szemeredi/`](polynomial-szemeredi/) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25223504.svg)](https://doi.org/10.5281/zenodo.25223504) | **Conditional** on a weak directional inverse estimate. Informal. |

The growth-gap theorem for arbitrary finitely generated groups is at the log-squared threshold. The stretched-exponential gaps apply to groups whose finitely generated perfect normal subgroups are finite, which includes residually soluble groups, and to groups separated by finite quotients with simple sections of bounded order. The gaps are not proved for arbitrary residually finite groups.

## Results by subject

Each row gives the manuscript, the directory with its source and code, and its archival record. For Zenodo, the version DOI identifies the exact deposit, and the concept DOI resolves to the latest version.

### Group theory: growth and approximate groups

| Result | Manuscript and source | Formalization | Status | Archive |
| :--- | :--- | :--- | :--- | :--- |
| One-radius log-squared growth gap for finitely generated groups; stretched-exponential gaps under additional hypotheses | [PDF](gromov-growth-gap/gromov-growth-gap.pdf) · [LaTeX](gromov-growth-gap/paper/main.tex) | [Lean 4](gromov-growth-gap/lean/), formalized | Unconditional | [10.5281/zenodo.25223354](https://doi.org/10.5281/zenodo.25223354) (concept [25223353](https://doi.org/10.5281/zenodo.25223353)) |
| The quantitative structure of approximate groups (48-page revision; supersedes v2.0.0) | [PDF](effective-approximate-groups/effective-approximate-groups.pdf) · [LaTeX](effective-approximate-groups/paper/main.tex) · [arXiv:2612.19666](https://arxiv.org/abs/2612.19666) | [Lean 4](effective-approximate-groups/lean/), formalized (v4.36.0; 326 modules, 4,716 declarations) | Unconditional | [arXiv:2612.19666](https://arxiv.org/abs/2612.19666) · Zenodo concept [25110209](https://doi.org/10.5281/zenodo.25110209) (v2.0.0: [25217882](https://doi.org/10.5281/zenodo.25217882)) |
| Effective local structure theorem (v1.3.0), with a one-scale stretched growth gap and nilpotent Marton in Lean 4 | [v1.3.0 release files](releases/effective-approximate-groups/v1.3.0/) | Lean 4 (v4.28.0), formalized for the results listed in the record | Manuscript superseded by v2.0.0 | [10.5281/zenodo.25137559](https://doi.org/10.5281/zenodo.25137559) |
| Elementary effective local structure theorem with singly exponential bounds (v1.0.0) | [v1.0.0 release files](releases/effective-approximate-groups/v1.0.0/) | Lean 4: qualitative BGT Theorem 2.10 only, not the explicit bounds | Superseded by v2.0.0 | [10.5281/zenodo.25110210](https://doi.org/10.5281/zenodo.25110210) |

### Additive combinatorics and ergodic theory

| Result | Manuscript and source | Formalization | Status | Archive |
| :--- | :--- | :--- | :--- | :--- |
| Trace bound for polynomial triples; quantitative joint intersectivity for all jointly intersective triples | [PDF](polynomial-szemeredi/papers/2026-12-15/triples.pdf) · [LaTeX](polynomial-szemeredi/papers/2026-12-15/triples.tex) | Informal | Unconditional; does not use the directional inverse theorem | [10.5281/zenodo.25223432](https://doi.org/10.5281/zenodo.25223432) (concept [25223431](https://doi.org/10.5281/zenodo.25223431)) |
| Quantitative polynomial recurrence for jointly intersective vector polynomials with full differences (revised) | [PDF](polynomial-szemeredi/papers/2026-12-15/directions.pdf) · [LaTeX](polynomial-szemeredi/papers/2026-12-15/directions.tex) | Informal | Unconditional | [10.5281/zenodo.25223436](https://doi.org/10.5281/zenodo.25223436) (concept [25223435](https://doi.org/10.5281/zenodo.25223435)) |
| Linear templates for polynomial recurrence | [PDF](polynomial-szemeredi/papers/templates.pdf) · [LaTeX](polynomial-szemeredi/papers/templates.tex) | [Lean 4](polynomial-szemeredi/lean/), partially formalized (selected algebraic steps) | Unconditional | [10.5281/zenodo.25208246](https://doi.org/10.5281/zenodo.25208246) |
| Polarization and true complexity of polynomial progressions | [PDF](polynomial-szemeredi/papers/polarized.pdf) · [LaTeX](polynomial-szemeredi/papers/polarized.tex) | [Lean 4](polynomial-szemeredi/lean/), partially formalized (signed-table identities) | Unconditional | [10.5281/zenodo.25208353](https://doi.org/10.5281/zenodo.25208353) |
| Polynomial sampling of multiple correlations of commuting transformations | [PDF](polynomial-szemeredi/papers/2026-12-15/sampling.pdf) · [LaTeX](polynomial-szemeredi/papers/2026-12-15/sampling.tex) | Informal | **Conditional** on a directional inverse estimate | [10.5281/zenodo.25223438](https://doi.org/10.5281/zenodo.25223438) (concept [25223437](https://doi.org/10.5281/zenodo.25223437)) |
| Resampling polynomial correlations along arbitrary polynomial shifts | [PDF](polynomial-szemeredi/papers/2026-12-15/anchored.pdf) · [LaTeX](polynomial-szemeredi/papers/2026-12-15/anchored.tex) | Informal | **Conditional** on a weak directional inverse estimate | [10.5281/zenodo.25223504](https://doi.org/10.5281/zenodo.25223504) (concept [25223503](https://doi.org/10.5281/zenodo.25223503)) |
| Five further manuscripts on complexity gaps, projected averages and mixed progressions (`gaps`, `steps`, `quotients`, `lifting`, `fibers`) | [`polynomial-szemeredi/papers/`](polynomial-szemeredi/papers/) | `gaps`: partially formalized; others informal | See [project README](polynomial-szemeredi/) | Collection [10.5281/zenodo.25208411](https://doi.org/10.5281/zenodo.25208411) |

### Algebraic and geometric combinatorics

| Result | Manuscript and source | Formalization | Status | Archive |
| :--- | :--- | :--- | :--- | :--- |
| Speyer's $g$-positivity conjecture and the tropical $f$-vector conjecture | [PDF](speyer-g-positivity/speyer-g-positivity.pdf) · [LaTeX](speyer-g-positivity/paper/main.tex) | [Lean 4](speyer-g-positivity/lean/), partially formalized (three classical inputs as explicit hypotheses) | Unconditional on paper | [10.5281/zenodo.25133033](https://doi.org/10.5281/zenodo.25133033) (concept [25133032](https://doi.org/10.5281/zenodo.25133032)) |
| Gal's conjecture, Charney–Davis and Singer vanishing for flag $\mathbb{F}_2$-homology spheres (`tate-gal-cochains`) | [PDF](gal-singer-flag-spheres/papers/tate-gal-cochains.pdf) · [LaTeX](gal-singer-flag-spheres/papers/tate-gal-cochains.tex) | [Lean 4](gal-singer-flag-spheres/lean/), partially formalized (algebraic cores) | Unconditional | [10.5281/zenodo.25208164](https://doi.org/10.5281/zenodo.25208164) |
| Seven further manuscripts on γ-positivity, Hughes-free division rings and weighted Atiyah/Singer problems | [`gal-singer-flag-spheres/papers/`](gal-singer-flag-spheres/papers/) | See [project README](gal-singer-flag-spheres/) | See project README | Collection [10.5281/zenodo.25208411](https://doi.org/10.5281/zenodo.25208411) |

### Combinatorics and probability

| Result | Manuscript and source | Verification | Status | Archive |
| :--- | :--- | :--- | :--- | :--- |
| Balance constants, majority cycles and the Gold Partition Conjecture through fourteen elements | [Directory](gold-partition-conjecture/) · [arXiv:2607.23926](https://arxiv.org/abs/2607.23926) | Exhaustive exact computation | Computer-assisted | Concept [10.5281/zenodo.21576029](https://doi.org/10.5281/zenodo.21576029); Release 2 [21696940](https://doi.org/10.5281/zenodo.21696940); Release 2.1 [21865430](https://doi.org/10.5281/zenodo.21865430) |
| Tuza's conjecture for graphs of maximum degree at most seven | [Directory](tuza-maximum-degree-seven/) · [arXiv:2608.06538](https://arxiv.org/abs/2608.06538) | 1,144 machine-checked local certificates | Computer-assisted | arXiv only ([10.48550/arXiv.2608.06538](https://doi.org/10.48550/arXiv.2608.06538)) |
| Pairwise negative correlation in the uniform random forest of $K_n$ | [Directory](uniform-forests-complete-graphs/) | Exact and analytic finite checks | Computer-assisted | [10.5281/zenodo.21833802](https://doi.org/10.5281/zenodo.21833802) (concept [21833801](https://doi.org/10.5281/zenodo.21833801)) |
| Pairwise edge correlations in random minimum spanning trees | [Directory](random-mst-correlations/) · [arXiv:2608.06816](https://arxiv.org/abs/2608.06816) | Proofs in paper; optional exact checks | Unconditional | Concept [10.5281/zenodo.21780629](https://doi.org/10.5281/zenodo.21780629); v1 [21780630](https://doi.org/10.5281/zenodo.21780630); v2 [21866174](https://doi.org/10.5281/zenodo.21866174) |

### Mathematical physics

| Result | Manuscript and source | Formalization | Status | Archive |
| :--- | :--- | :--- | :--- | :--- |
| Gauge fixing, conditional independence and transfer-spectrum results for four-dimensional SU(2) Wilson lattice gauge theory (5 manuscripts). These do not address the Yang–Mills mass gap problem. | [`yang-mills-lattice/`](yang-mills-lattice/) | [Lean 4](yang-mills-lattice/lean/), partially formalized (finite lemmas) | See [project README](yang-mills-lattice/) | Collection [10.5281/zenodo.25208411](https://doi.org/10.5281/zenodo.25208411) |

## Archived collection of 14 December 2026

Zenodo record [10.5281/zenodo.25208411](https://doi.org/10.5281/zenodo.25208411) archives 21 preprints in three tracks ([`gal-singer-flag-spheres/`](gal-singer-flag-spheres/), [`polynomial-szemeredi/`](polynomial-szemeredi/), [`yang-mills-lattice/`](yang-mills-lattice/)), their Lean 4 (v4.28.0) suites and three `AUDIT.md` reports. The audits were conducted by an AI system (Claude Opus 5.5) and are not human peer review. Three manuscripts also have their own records: [25208164](https://doi.org/10.5281/zenodo.25208164) (`tate-gal-cochains`), [25208246](https://doi.org/10.5281/zenodo.25208246) (`templates`) and [25208353](https://doi.org/10.5281/zenodo.25208353) (`polarized`). Per-paper audit and formalization scope is given in each track README and in `lean/AUDIT.md` and `lean/FORMALIZATION.md`.

The Lean 4 suites in that collection use `leanprover/lean4:v4.28.0` with Mathlib `v4.28.0` and `warningAsError = true`. They contain no `sorry`, `admit` or custom `axiom`. External theorems enter as explicit hypothesis structures (`Interfaces.lean`) or are documented as unformalized.

## Imported projects

These projects were developed in standalone repositories. The table records the original Git commits used for the import and links to the archived release files.

| Project | Original commit | Release files |
| --- | --- | --- |
| [The quantitative structure of approximate groups](effective-approximate-groups/) | `9bd0b9c3c6b8d57fdb0c41245e0a76aa0a320671` | [Archive](releases/effective-approximate-groups/) |
| [Speyer positivity and tropical face numbers](speyer-g-positivity/) | `ff86d9d143c4331cc13af0acbfe1a3448f15efbf` | [Archive](releases/speyer-g-positivity/) |
| [Gold Partition and poset balance](gold-partition-conjecture/) | `dd1d44610be8cc2576cfeac333e45267ff349cda` | [Archive](releases/gold-partition-conjecture/) |
| [Tuza's conjecture for maximum degree seven](tuza-maximum-degree-seven/) | `bf8415fac44f4eeed6c0f7a2273b843d689b065e` | [Archive](releases/tuza-maximum-degree-seven/) |
| [Uniform forests of complete graphs](uniform-forests-complete-graphs/) | `59438763dede8393762731990c0d7a6b4ad348fd` | [Archive](releases/uniform-forests-complete-graphs/) |
| [Random minimum spanning trees](random-mst-correlations/) | `01d926a80afe4a05446ae1196e7bf8a7709fde6d` | [Archive](releases/random-mst-correlations/) |

Each imported project keeps its own license terms.

## Releases and checksums

- [Standalone release archive](releases/) contains the original downloads and their SHA-256 checksums.
- [v2026.12.15.1](https://github.com/agupta/math/releases/tag/v2026.12.15.1): current snapshot, with the Zenodo upload packages for the five preprints of 15 December.
- [v2026.12.15](https://github.com/agupta/math/releases/tag/v2026.12.15): first public release of those preprints.
- [`CHECKSUMS.sha256`](CHECKSUMS.sha256) lists the 42 files archived in [10.5281/zenodo.25208411](https://doi.org/10.5281/zenodo.25208411). [`CHECKSUMS-2026-12-15.sha256`](CHECKSUMS-2026-12-15.sha256) lists the growth-gap project and the four 15 December recurrence manuscripts.

```sh
shasum -a 256 -c CHECKSUMS.sha256
shasum -a 256 -c CHECKSUMS-2026-12-15.sha256
```

## Citation

Cite the Zenodo version DOI of the specific manuscript, or the arXiv identifier where one exists. For example:

> A. Gupta, *Log-squared and stretched-exponential one-radius growth gaps for finitely generated groups*, preprint (2026), Zenodo, [doi:10.5281/zenodo.25223354](https://doi.org/10.5281/zenodo.25223354).

## AI assistance

The proof strategies, manuscripts, audits and formal proofs were developed with substantial assistance from AI systems, under my problem selection, direction and checking. Each project README describes the extent. Lean 4 checks cover only the statements named in each project's formalization notes. Independent scrutiny is welcome.

## License

Unless a project states otherwise, manuscripts and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and Lean 4 code and scripts under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0). See [`LICENSE`](LICENSE) and the license files in each project.
