# The quantitative structure of approximate groups

Anish Gupta

[Paper (PDF)](effective-approximate-groups.pdf) · [LaTeX](paper/main.tex) · [References](paper/refs.bib) · [arXiv:2612.19666](https://arxiv.org/abs/2612.19666) · [Lean 4](lean/) · [Zenodo](https://doi.org/10.5281/zenodo.25110209)

This repository contains an elementary, finitary proof of a quasipolynomial [Breuillard–Green–Tao local structure theorem](https://doi.org/10.1007/s10240-012-0043-9) in $A^4$ (avoiding ultraproducts and the Gleason–Yamabe theorem), together with sharp factorial obstructions showing that polynomial bounds fail in general, and an unconditional Lean 4 formalization over pure Mathlib.

The current 48-page manuscript ([effective-approximate-groups.pdf](effective-approximate-groups.pdf)) is the expanded revision of [arXiv:2612.19666](https://arxiv.org/abs/2612.19666), superseding both the singly exponential `v1` proof and the earlier 29-page `v2.0.0` draft archived at [10.5281/zenodo.25217882](https://doi.org/10.5281/zenodo.25217882), and adding a self-contained spectral appendix. A companion directory ([gromov-growth-gap](../gromov-growth-gap/)) develops one-radius log-squared and stretched-exponential growth gaps separately. (The earlier `v1.3.0` tag and Zenodo record preserve the nilpotent Marton formalization.)

## Results

Let $A$ be a $K$-approximate group in a symmetric $200$-local group (or a global group), and put $k = \max(2, \lceil K\rceil)$ and $u = \max(2^{32}, \lceil \log_2 k\rceil)$.

**Quasipolynomial local and global structure in $A^4$.** Every such $A$ contains in $A^4$ a nonempty coset nilprogression $P$ in $C$-normal form with rank and step at most $u^{11\,560\,000}$, $C \le 2^{u^{11\,560\,000}}$, size loss $|A| \le 2^{u^{23\,120\,000}}|P|$, and a covering $A \subseteq X \cdot P$ with $X \subseteq A$ and $|X| \le 2^{u^{23\,120\,000}}$ ([lean/EffectiveBGT/QuasipolyBGTStatement.lean](lean/EffectiveBGT/QuasipolyBGTStatement.lean), [lean/EffectiveBGT/QuasipolyGlobalStatement.lean](lean/EffectiveBGT/QuasipolyGlobalStatement.lean)). Simultaneously enforcing logarithmic nilpotency step $2^s \le 4k^7$ (i.e. $s \le 7\log_2 k + 2$) and exact $4^r$-normal form keeps the rank at most $u^{11\,560\,000}$ with size and covering loss at most $2^{u^{69\,360\,001}}$ ([lean/EffectiveBGT/StepQuasipolyStatement.lean](lean/EffectiveBGT/StepQuasipolyStatement.lean), [lean/EffectiveBGT/StepQuasipolyGlobalStatement.lean](lean/EffectiveBGT/StepQuasipolyGlobalStatement.lean)). In torsion-free global groups, every subgroup of the extracted finite-by-nilpotent group has rank $2^r \le k^7$ at quasipolynomial loss ([lean/EffectiveBGT/QuasiRankStatement.lean](lean/EffectiveBGT/QuasiRankStatement.lean)); in general global groups, the remaining rank obstruction is confined to finite central torsion in the quotient ([lean/EffectiveBGT/CentralRankStatement.lean](lean/EffectiveBGT/CentralRankStatement.lean)).

**Quasipolynomial long roots.** For every integer $N \ge 1$, putting $u_N = \max(2^{32}, \lceil\log_2 k\rceil, \lceil\log_2 N\rceil)$, there is $X \subseteq A$ with $|A| \le 2^{u_N^{3501}}|X|$ such that $B = X^{-1}X$ has $B^n$ defined and contained in $A^4$ for all $n \le N$ ([lean/EffectiveBGT/LongRootStatement.lean](lean/EffectiveBGT/LongRootStatement.lean), [lean/EffectiveBGT/GlobalLongRootStatement.lean](lean/EffectiveBGT/GlobalLongRootStatement.lean)).

**Factorial obstructions to polynomial bounds.** Polynomial coset covering and polynomial progression bounds fail in general: for every $n \ge 1$, there exists a $(2^n+1)$-approximate group (admitting an inverse-closed covering set $X \subseteq A$ of size $2^n$, or $2^n+1$ when adjoining the identity) requiring at least $n!$ translates of any finite-by-nilpotent subgroup regardless of kernel, rank or class ([lean/EffectiveBGT/LatticeObstructionStatement.lean](lean/EffectiveBGT/LatticeObstructionStatement.lean)), and a $(2^n+1)$-approximate group in which every normal-form coset nilprogression $P \subseteq A^d$ satisfies $n!|P| \le d^n|A|$ ([lean/EffectiveBGT/ProgressionObstructionStatement.lean](lean/EffectiveBGT/ProgressionObstructionStatement.lean)). Even in abelian groups, long roots with $K = 2^n+1$ (using $2^n$ inverse-closed corner centres) and $N = 2^{m+3}$ can require at least $mn$ bits of density loss ([lean/EffectiveBGT/BoxRootStatement.lean](lean/EffectiveBGT/BoxRootStatement.lean)).

**Additional formalized corollaries.** The [lean/EffectiveBGT/](lean/EffectiveBGT/) directory also retains the qualitative Theorem 2.10 ([lean/EffectiveBGT/Statement.lean](lean/EffectiveBGT/Statement.lean)), the singly exponential `v1` and `Ultra` theorems ([lean/EffectiveBGT/ExplicitStatement.lean](lean/EffectiveBGT/ExplicitStatement.lean), [lean/EffectiveBGT/UltraStatement.lean](lean/EffectiveBGT/UltraStatement.lean)), direct one-scale relative growth gaps ([lean/EffectiveBGT/GrowthStatement.lean](lean/EffectiveBGT/GrowthStatement.lean), [lean/EffectiveBGT/QuasipolyGrowthStatement.lean](lean/EffectiveBGT/QuasipolyGrowthStatement.lean)), logarithmic rank and step $r, s \le 2\log_2 K$ in an explicit power $A^{m(K)}$ of fixed exponential height together with explicit BGT §11 corollaries ([lean/EffectiveBGT/LogRankStatement.lean](lean/EffectiveBGT/LogRankStatement.lean), [lean/EffectiveBGT/FixedStatement.lean](lean/EffectiveBGT/FixedStatement.lean), [lean/EffectiveBGT/ExplicitCorollariesStatement.lean](lean/EffectiveBGT/ExplicitCorollariesStatement.lean)), local-to-global embedding in $A^4$ ([lean/EffectiveBGT/EmbeddingStatement.lean](lean/EffectiveBGT/EmbeddingStatement.lean)), and bounded-torsion extraction ([lean/EffectiveBGT/TorsionStatement.lean](lean/EffectiveBGT/TorsionStatement.lean)).

## Lean 4 verification

The formalization targets Lean `v4.36.0` and pure Mathlib (no other Lean dependencies). All global subgroup, growth, obstruction and §11 corollary statement files ([GlobalStatement.lean](lean/EffectiveBGT/GlobalStatement.lean), [QuasipolyGlobalStatement.lean](lean/EffectiveBGT/QuasipolyGlobalStatement.lean), [StepQuasipolyGlobalStatement.lean](lean/EffectiveBGT/StepQuasipolyGlobalStatement.lean), [QuasiRankStatement.lean](lean/EffectiveBGT/QuasiRankStatement.lean), [CentralRankStatement.lean](lean/EffectiveBGT/CentralRankStatement.lean), [GrowthStatement.lean](lean/EffectiveBGT/GrowthStatement.lean), [QuasipolyGrowthStatement.lean](lean/EffectiveBGT/QuasipolyGrowthStatement.lean), [LatticeObstructionStatement.lean](lean/EffectiveBGT/LatticeObstructionStatement.lean), [BoxRootStatement.lean](lean/EffectiveBGT/BoxRootStatement.lean), and [ExplicitCorollariesStatement.lean](lean/EffectiveBGT/ExplicitCorollariesStatement.lean)) import only standard Mathlib modules. See [lean/README.md](lean/README.md) for a guide to the modules.

All 326 project modules and 4,716 audited declarations compile with `-DwarningAsError=true`, zero `sorry`s, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```sh
cd lean
python3 scripts/cache.py
lake build
lake env lean -DwarningAsError=true EffectiveBGT/Checks.lean
bash scripts/release.sh
```

## Building the paper

[paper/](paper/) holds [main.tex](paper/main.tex) and [refs.bib](paper/refs.bib). The [Makefile](Makefile) uses pdfLaTeX, BibTeX, the AMS classes, TikZ and Latin Modern:

- `make` builds `paper/main.pdf`.
- `make check` builds the paper and checks the logs for warnings or box errors.
- `make snapshot` runs `make check` and updates `effective-approximate-groups.pdf`.
- `make arxiv` packages `main.tex` and `main.bbl` into `arxiv.tar.gz`.
- `make clean` removes build products.

## AI disclosure

The proof strategies, the manuscript and the Lean 4 code in this repository were largely generated by large language models, under the author's problem selection, direction and verification workflow. Every theorem stated above is checked unconditionally by the Lean 4 kernel (`lean/EffectiveBGT/Checks.lean`, `lean/scripts/release.sh`). Independent scrutiny of both the manuscript and the Lean statements is welcome.

## Citation

```bibtex
@misc{GuptaQuantitativeApproximateGroups,
  author        = {Gupta, Anish},
  title         = {The quantitative structure of approximate groups},
  year          = {2026},
  eprint        = {2612.19666},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  doi           = {10.5281/zenodo.25110209},
  url           = {https://github.com/agupta/math/tree/main/effective-approximate-groups}
}
```

## License

The manuscript (`paper/`, `effective-approximate-groups.pdf`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean 4 formalization (`lean/`) and scripts are licensed under the [Apache License 2.0](lean/LICENSE).
