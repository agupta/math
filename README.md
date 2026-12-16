# Selected mathematics preprints

**Anish Gupta** · [ORCID](https://orcid.org/0009-0008-8137-7729) · [arXiv preprints](PUBLICATIONS.md#arxiv-preprints) · [Full publication index](PUBLICATIONS.md)

## Structure and growth of groups

How much algebraic structure can one recover from a single finite set? These two papers study what happens when a set grows slowly under multiplication. The principal results have Lean 4 proofs over Mathlib.

### The quantitative structure of approximate groups

For a $K$-approximate group $A$, the fourth power $A^4$ contains a coset nilprogression of polylogarithmic rank and logarithmic step. Quasipolynomially many translates suffice to cover $A$.

The paper also gives a limit on how far this bound can improve. For every $n \ge 1$, some $(2^n+1)$-approximate group meets at least $n!$ cosets of every finite-by-nilpotent subgroup.

[Paper](effective-approximate-groups/effective-approximate-groups.pdf) · [arXiv:2612.19666](https://arxiv.org/abs/2612.19666) · [Structure theorem in Lean](effective-approximate-groups/lean/EffectiveBGT/StepQuasipolyStatement.lean) · [Lower bound in Lean](effective-approximate-groups/lean/EffectiveBGT/LatticeObstructionStatement.lean) · [Proofs and build instructions](effective-approximate-groups/) · [Zenodo](https://doi.org/10.5281/zenodo.25110209)

### A growth gap from one ball

Let $S$ be a finite symmetric generating set containing the identity. If, at a **single integer radius** $R ≥ 1$,

$$
|S^R| \leq \exp\!\left(\frac{(\log R)^2}{10^{220}}\right),
$$

then the group has a nilpotent subgroup of finite index. The paper also gives stronger, stretched-exponential bounds under additional hypotheses, including for residually soluble groups.

[Paper](gromov-growth-gap/gromov-growth-gap.pdf) · [General theorem in Lean](gromov-growth-gap/lean/GrowthGap/LogSquaredGapStatement.lean) · [Perfect-subgroup reduction in Lean](gromov-growth-gap/lean/GrowthGap/PerfectGapStatement.lean) · [Proofs and build instructions](gromov-growth-gap/) · [Zenodo](https://doi.org/10.5281/zenodo.25223354)

## Polynomial recurrence

### Quantitative polynomial Szemerédi theorem in the integers

For any fixed list of distinct integer-valued polynomials in any number of parameters, the paper gives an explicit density bound for sets avoiding the pattern. The only arithmetic condition is that the shifts have a common zero modulo every positive integer. The Lean development checks selected steps of the proof.

[Paper](polynomial-szemeredi/papers/templates.pdf) · [Formalization scope](polynomial-szemeredi/lean/FORMALIZATION.md) · [Zenodo](https://doi.org/10.5281/zenodo.25208246)

## Conjectures in combinatorics and topology

- **[Speyer’s polynomial and tropical face numbers](speyer-g-positivity/speyer-g-positivity.pdf)**. The manuscript proposes coefficientwise nonnegativity for all matroids and bounds on the numbers of bounded faces of tropical linear spaces. The [Lean proof](speyer-g-positivity/lean/README.md#remaining-classical-inputs) assumes three classical inputs.
- **[Gal’s conjecture and Singer vanishing](gal-singer-flag-spheres/papers/tate-gal-cochains.pdf)**. The manuscript uses Tate squares to connect homology vanishing to nonnegativity of the gamma vector of flag homology spheres. The [formalization](gal-singer-flag-spheres/lean/AUDIT.md) covers parts of the argument.

These preprints were developed with substantial AI assistance and have not undergone independent peer review. Lean checks the precise formal statements linked above.

[All manuscripts, verification notes and archival records](PUBLICATIONS.md) · [Citation guidance](PUBLICATIONS.md#citation) · [Licensing](PUBLICATIONS.md#license)
