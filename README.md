# Mathematics Preprints and Lean 4 Formalizations

**Author:** Anish Gupta (Independent researcher, New York, NY, USA)  
**ORCID:** [`0009-0008-8137-7729`](https://orcid.org/0009-0008-8137-7729)  
**Contact:** `ag2269@cantab.ac.uk`  

## December 15, 2026 · New and revised preprints

| Manuscript | Scope |
| --- | --- |
| [One-radius growth gaps](gromov-growth-gap/gromov-growth-gap.pdf) · [proofs](gromov-growth-gap/) | Log-squared gap for general groups and stretched-exponential gaps under additional hypotheses. Lean 4.36.0. |
| [A trace bound for polynomial triples](polynomial-szemeredi/papers/2026-12-15/triples.pdf) | Quantitative joint intersectivity for triples. |
| [Directions at different scales](polynomial-szemeredi/papers/2026-12-15/directions.pdf) | Revised version. [Earlier archived text](polynomial-szemeredi/papers/directions.pdf). |
| [Sampling a corner at polynomial times](polynomial-szemeredi/papers/2026-12-15/sampling.pdf) | **Conditional** on a directional inverse estimate. |
| [Resampling polynomial correlations](polynomial-szemeredi/papers/2026-12-15/anchored.pdf) | **Conditional** on a directional inverse estimate. |

The four [recurrence manuscripts](polynomial-szemeredi/papers/2026-12-15/) are AI-assisted preprints undergoing review. The earlier Lean suite does not certify them.

## Research projects

| Project | Original snapshot |
| --- | --- |
| [Quasipolynomial structure of approximate groups](effective-approximate-groups/) | [9bd0b9c3](https://github.com/agupta/effective-approximate-groups/tree/9bd0b9c3c6b8d57fdb0c41245e0a76aa0a320671) |
| [Speyer positivity and tropical face numbers](speyer-g-positivity/) | [ff86d9d1](https://github.com/agupta/speyer-g-positivity/tree/ff86d9d143c4331cc13af0acbfe1a3448f15efbf) |
| [Gold Partition and poset balance](gold-partition-conjecture/) | [dd1d4461](https://github.com/agupta/gold-partition-conjecture/tree/dd1d44610be8cc2576cfeac333e45267ff349cda) |
| [Tuza’s conjecture for maximum degree seven](tuza-maximum-degree-seven/) | [bf8415fa](https://github.com/agupta/tuza-maximum-degree-seven/tree/bf8415fac44f4eeed6c0f7a2273b843d689b065e) |
| [Uniform forests of complete graphs](uniform-forests-complete-graphs/) | [59438763](https://github.com/agupta/uniform-forests-complete-graphs/tree/59438763dede8393762731990c0d7a6b4ad348fd) |
| [Random minimum spanning trees](random-mst-correlations/) | [01d926a8](https://github.com/agupta/random-mst-correlations/tree/01d926a80afe4a05446ae1196e7bf8a7709fde6d) |
| [Bounded prime gaps (exploratory, target 236 remains open in this project)](prime-gap-236-ultra/) | [e4752de1](https://github.com/agupta/prime-gap-236-ultra/tree/e4752de1ced459ab0dee87f42b7bea6d0445c6b5) |

Run project commands from the linked directory. Original tags and releases remain in the source repositories. Each imported project retains its own licensing terms. The prime-gap snapshot carries no new license.

## December 14, 2026 · Archived collection



| Deposit | Scope | Zenodo DOI |
| :--- | :--- | :--- |
| **1** | *Tate squares, Singer vanishing and Gal's conjecture* (`tate-gal-cochains`) | [`10.5281/zenodo.25208164`](https://doi.org/10.5281/zenodo.25208164) |
| **2** | *Linear templates for polynomial recurrence* (`templates`) | [`10.5281/zenodo.25208246`](https://doi.org/10.5281/zenodo.25208246) |
| **3** | *What polynomial progressions see: Polarization and true complexity* (`polarized`) | [`10.5281/zenodo.25208353`](https://doi.org/10.5281/zenodo.25208353) |
| **4** | Complete 21-Preprint & Lean 4 Verification Archive (all 3 tracks) | [`10.5281/zenodo.25208411`](https://doi.org/10.5281/zenodo.25208411) |

This deposit collects 21 mathematical preprints together with AI-conducted proof audits (`AUDIT.md`, run by Claude Opus 5.5 — **not human peer review**) and companion Lean 4 (`v4.28.0`) formalizations across three tracks:

1. **[`gal-singer-flag-spheres/`](gal-singer-flag-spheres/)** — Gal's conjecture, the Charney–Davis conjecture, characteristic-two and $\ell^2$ Singer vanishing, link/equator $\gamma$-monotonicity, and weighted Atiyah/Singer problems for flag spheres and right-angled Coxeter/Artin groups.
2. **[`polynomial-szemeredi/`](polynomial-szemeredi/)** — Quantitative bounds for the general multidimensional polynomial Szemerédi theorem (Bergelson–Leibman–Lesigne) over $\mathbb{Z}$, and polarized complexity resolving open questions on algebraic vs. true / Weyl vs. Host–Kra complexity.
3. **[`yang-mills-lattice/`](yang-mills-lattice/)** — Structural, gauge-fixing, conditional-independence, weak-coupling no-go, and transfer-spectrum theorems in four-dimensional $\mathrm{SU}(2)$ Wilson lattice gauge theory. *(Explicitly does **not** prove or claim the Yang–Mills mass gap.)*

---

## Flagship Results & Verification Status

> **Editorial transparency:** All `AUDIT.md` reports in this repository were conducted by **AI systems (Claude Opus 5.5)**, not by human peer referees. None of these manuscripts have undergone human journal refereeing yet. The Lean 4 suites verify algebraic/combinatorial cores and proof architectures (`AUDIT.md` and `FORMALIZATION.md` list per-step scope and external hypotheses explicitly).

| Track | Flagship Manuscript | Main Theorem(s) | Pages | AI Audit (`AUDIT.md`) & Lean 4 (`v4.28.0`) Status |
| :--- | :--- | :--- | :---: | :--- |
| **Algebraic Topology & Combinatorics** | [`tate-gal-cochains`](gal-singer-flag-spheres/papers/tate-gal-cochains.pdf) ([TeX](gal-singer-flag-spheres/papers/tate-gal-cochains.tex), [DOI](https://doi.org/10.5281/zenodo.25208164)) | **Gal's conjecture** ($\gamma_j(X) \ge 0$), **Charney–Davis conjecture**, and **mod-$2$ & $\ell^2$ Singer vanishing** for finite aspherical $\mathbb{F}_2$-PD complexes whose $\pi_1$ embeds in a RAAG (including all flag $\mathbb{F}_2$-homology spheres). | 11 | AI audit ([`AUDIT.md`](gal-singer-flag-spheres/lean/AUDIT.md)): **MINOR CLARIFICATIONS**, zero logical gaps found (`Henneke–López-Álvarez` `arXiv:2006.08454` v2 Thm 4.2 checked verbatim for infinite-rank free $F$ in char 2). Lean 4: 9 modules, **41 `#print axioms` checks** passing `scripts/release.sh` with standard Lean axioms only. |
| **Algebraic Topology & Combinatorics** | [`gamma-positivity`](gal-singer-flag-spheres/papers/gamma-positivity.pdf) ([TeX](gal-singer-flag-spheres/papers/gamma-positivity.tex)) | Unified proof of Gal's conjecture plus **link and equator monotonicity** ($\gamma(X) \ge \gamma(\operatorname{lk}_X v)$ and induced equators) for flag $\mathbb{F}_2$-homology spheres. | 29 | Algebraic cores of link and equator inequalities formalized in [`LinkGamma.lean`](gal-singer-flag-spheres/lean/GalSinger/LinkGamma.lean); full prose audit pending. |
| **Additive Combinatorics & Ergodic Theory** | [`templates`](polynomial-szemeredi/papers/templates.pdf) ([TeX](polynomial-szemeredi/papers/templates.tex), [DOI](https://doi.org/10.5281/zenodo.25208246)) | **Quantitative Polynomial Szemerédi Theorem over $\mathbb{Z}$**: for any fixed jointly intersective integer-valued polynomials in any number of parameters, avoiding sets in $[N]$ have density $\le C\exp(-(\log^{(5)} N)^c)$. | 13 | AI audit ([`AUDIT.md`](polynomial-szemeredi/lean/AUDIT.md)): **MINOR CLARIFICATIONS**, zero failed steps (`Kravitz–Kuca–Leng` `arXiv:2407.08636` v3 Thm 1.6 growing-$V$ scaling & $E_5$ closure checked). Lean 4: 7 modules, **51 `#print axioms` checks** passing `scripts/release.sh` ([`FORMALIZATION.md`](polynomial-szemeredi/lean/FORMALIZATION.md)). |
| **Additive Combinatorics & Ergodic Theory** | [`polarized`](polynomial-szemeredi/papers/polarized.pdf) ([TeX](polynomial-szemeredi/papers/polarized.tex), [DOI](https://doi.org/10.5281/zenodo.25208353)) | **Polarized complexity**: characterizes prime-field true complexity and Host–Kra complexity via finite rational linear algebra, and proves the **existence** of a finite polynomial progression separating algebraic/Weyl complexity ($3$) from true/Host–Kra complexity ($4$). | 15 | AI audit ([`AUDIT.md`](polynomial-szemeredi/lean/AUDIT.md)): algebra verified; counterexample uses a probabilistic existence lemma requiring $\ge 2^{87}$ positions (not written out explicitly). Underlying signed-table identities and `gaps` step-2 sharp bound formalized unconditionally in Lean 4. |
| **Mathematical Physics (Lattice Gauge Theory)** | [`CoulombCubes`](yang-mills-lattice/papers/CoulombCubes.pdf) ([TeX](yang-mills-lattice/papers/CoulombCubes.tex)) | Slice Coulomb gauge, Polyakov order, and static potential asymptotics $3(G_3(0)-G_3(v))$ up to exponential scale $e^{c\beta}$ in 4D fundamental $\mathrm{SU}(2)$ Wilson theory. *(Does **not** claim a mass gap.)* | 51 | AI audit of all 5 papers ([`AUDIT.md`](yang-mills-lattice/lean/AUDIT.md)): `NeutralMode` **SOLID**; `PlaneEntropy`, `CoulombCubes`, `GaussianBridge`, `WindingTransfer` **MINOR FIXES**, zero fatal gaps found. Lean 4: 5 modules, **47 mathematical theorems** (**48 `#print axioms` checks** including `scaffold_ok`) passing `scripts/release.sh`. |

---

## Complete Manuscript Index (21 Preprints)

### 1. [`gal-singer-flag-spheres/`](gal-singer-flag-spheres/) (8 papers + Lean 4 suite)
- [`tate-gal-cochains.pdf`](gal-singer-flag-spheres/papers/tate-gal-cochains.pdf) ([TeX](gal-singer-flag-spheres/papers/tate-gal-cochains.tex), 11 pp) — *Tate squares, Singer vanishing and Gal's conjecture* ([`10.5281/zenodo.25208164`](https://doi.org/10.5281/zenodo.25208164))
- [`gamma-positivity.pdf`](gal-singer-flag-spheres/papers/gamma-positivity.pdf) ([TeX](gal-singer-flag-spheres/papers/gamma-positivity.tex), 29 pp) — *Gamma positivity for flag spheres, links and equators*
- [`hughes-singer.pdf`](gal-singer-flag-spheres/papers/hughes-singer.pdf) ([TeX](gal-singer-flag-spheres/papers/hughes-singer.tex), 12 pp) — *Hughes-free division rings, integral lifts and Singer vanishing*
- [`weighted-counterexample.pdf`](gal-singer-flag-spheres/papers/weighted-counterexample.pdf) ([TeX](gal-singer-flag-spheres/papers/weighted-counterexample.tex), 6 pp) — *Infinitely many pieces for a weighted Atiyah kernel*
- [`weighted-singer.pdf`](gal-singer-flag-spheres/papers/weighted-singer.pdf) ([TeX](gal-singer-flag-spheres/papers/weighted-singer.tex), 4 pp) — *Coupling the weights in right-angled Singer vanishing*
- [`weighted-atiyah.pdf`](gal-singer-flag-spheres/papers/weighted-atiyah.pdf) ([TeX](gal-singer-flag-spheres/papers/weighted-atiyah.tex), 6 pp) — *Free conjugation and weighted Atiyah ranks*
- [`koszul-division.pdf`](gal-singer-flag-spheres/papers/koszul-division.pdf) ([TeX](gal-singer-flag-spheres/papers/koszul-division.tex), 11 pp) — *Division rings for Koszul duals of flag face rings*
- [`flag-gamma-two.pdf`](gal-singer-flag-spheres/papers/flag-gamma-two.pdf) ([TeX](gal-singer-flag-spheres/papers/flag-gamma-two.tex), 17 pp) — *The second $\gamma$ coefficient of flag spheres: Face differences and equality*

### 2. [`polynomial-szemeredi/`](polynomial-szemeredi/) (8 papers + Lean 4 suite)
- [`templates.pdf`](polynomial-szemeredi/papers/templates.pdf) ([TeX](polynomial-szemeredi/papers/templates.tex), 13 pp) — *Linear templates for polynomial recurrence* ([`10.5281/zenodo.25208246`](https://doi.org/10.5281/zenodo.25208246))
- [`directions.pdf`](polynomial-szemeredi/papers/directions.pdf) ([TeX](polynomial-szemeredi/papers/directions.tex), 19 pp) — *Directions at different scales and quantitative polynomial recurrence*
- [`polarized.pdf`](polynomial-szemeredi/papers/polarized.pdf) ([TeX](polynomial-szemeredi/papers/polarized.tex), 15 pp) — *What polynomial progressions see: Polarization and true complexity* ([`10.5281/zenodo.25208353`](https://doi.org/10.5281/zenodo.25208353))
- [`gaps.pdf`](polynomial-szemeredi/papers/gaps.pdf) ([TeX](polynomial-szemeredi/papers/gaps.tex), 6 pp) — *The sharp cost of the second step: Which polynomial identities can a torus miss?*
- [`steps.pdf`](polynomial-szemeredi/papers/steps.pdf) ([TeX](polynomial-szemeredi/papers/steps.tex), 7 pp) — *Every step is necessary: Polynomial identities and the action of high vector fields*
- [`quotients.pdf`](polynomial-szemeredi/papers/quotients.pdf) ([TeX](polynomial-szemeredi/papers/quotients.tex), 14 pp) — *The true complexity of projected polynomial averages*
- [`lifting.pdf`](polynomial-szemeredi/papers/lifting.pdf) ([TeX](polynomial-szemeredi/papers/lifting.tex), 17 pp) — *Positive lifts for mixed polynomial progressions*
- [`fibers.pdf`](polynomial-szemeredi/papers/fibers.pdf) ([TeX](polynomial-szemeredi/papers/fibers.tex), 15 pp) — *Displacing a common difference and a sharp Fourier bound for polynomial progressions*

### 3. [`yang-mills-lattice/`](yang-mills-lattice/) (5 papers + Lean 4 suite)
- [`CoulombCubes.pdf`](yang-mills-lattice/papers/CoulombCubes.pdf) ([TeX](yang-mills-lattice/papers/CoulombCubes.tex), 51 pp) — *Coulomb gauges on slices and exponential scales in Wilson lattice gauge theory*
- [`GaussianBridge.pdf`](yang-mills-lattice/papers/GaussianBridge.pdf) ([TeX](yang-mills-lattice/papers/GaussianBridge.tex), 16 pp) — *A spacetime gauge at weak coupling for four-dimensional Wilson fields*
- [`PlaneEntropy.pdf`](yang-mills-lattice/papers/PlaneEntropy.pdf) ([TeX](yang-mills-lattice/papers/PlaneEntropy.tex), 20 pp) — *Conditional independence at an infinite slice in Wilson lattice gauge theory*
- [`NeutralMode.pdf`](yang-mills-lattice/papers/NeutralMode.pdf) ([TeX](yang-mills-lattice/papers/NeutralMode.tex), 18 pp) — *An exponentially small neutral transfer gap near the fundamental $\mathrm{SU}(2)$ action*
- [`WindingTransfer.pdf`](yang-mills-lattice/papers/WindingTransfer.pdf) ([TeX](yang-mills-lattice/papers/WindingTransfer.tex), 34 pp) — *The Wilson transfer spectrum from a single four-link path*

---

## Lean 4 Verification Standards

Each Lean 4 suite in the December 14 collection (`gal-singer-flag-spheres/lean/`, `polynomial-szemeredi/lean/`, `yang-mills-lattice/lean/`, merged onto `main`) follows the same verification standard as [`agupta/speyer-g-positivity`](https://github.com/agupta/speyer-g-positivity):

- **Toolchain:** `leanprover/lean4:v4.28.0` with `mathlib` pinned to `rev = "v4.28.0"`.
- **Zero warnings / zero escapes:** `warningAsError = true` in `lakefile.toml`, zero occurrences of `sorry`, `admit`, or custom `axiom`s verified by `scripts/release.sh` and `#print axioms` in `Checks.lean` (every checked theorem depends only on standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).
- **Explicit interfaces & honest scope:** Unformalized classical external theorems or analytic inputs are never introduced via `axiom`; they are passed explicitly as hypothesis structures in `Interfaces.lean` (or left explicitly unformalized and documented in `AUDIT.md` / `FORMALIZATION.md`).

---

## Checksums

All 42 curated source and compiled PDF files archived in Zenodo deposit [`10.5281/zenodo.25208411`](https://doi.org/10.5281/zenodo.25208411) are indexed in [`CHECKSUMS.sha256`](CHECKSUMS.sha256):

```bash
sha256sum -c CHECKSUMS.sha256
```

## AI-Assistance Disclosure

These manuscripts, their `AUDIT.md` proof audits (performed by Claude Opus 5.5), and their Lean 4 formalizations were developed by Anish Gupta with substantial assistance from frontier AI research and coding systems for proof exploration, drafting, automated auditing, and formalization. No manuscript here has yet undergone human peer review; readers should inspect the manuscripts, `AUDIT.md` / `FORMALIZATION.md` scope tables, and Lean 4 proofs directly.

## License for the December 14 collection

- **Manuscripts, PDFs, and audit documents:** [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Lean 4 formalizations and scripts:** [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0)

See [`LICENSE`](LICENSE) for full terms.
