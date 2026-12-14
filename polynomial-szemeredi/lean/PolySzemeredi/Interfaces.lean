import Mathlib

/-!
# External published interfaces

Published theorems that are not in Mathlib are recorded here **only** as
explicit Lean `structure`s. A theorem that needs one takes it as an explicit
argument. This file postulates nothing, and nothing here is asserted to be
true.

## Kravitz–Kuca–Leng, Theorem 1.6 (`KKLTheorem16`)

N. Kravitz, B. Kuca, J. Leng, *Quantitative concatenation for polynomial box
norms*, `arXiv:2407.08636v3` (21 Jan 2026), Theorem 1.6
(TeX label `T: single box norm bound`), with box norms as in their eq. (19)
(TeX label `E: box norm`). The statement only involves finitely supported
functions `ℤ^D → ℂ`, so it can be stated faithfully in Mathlib.

The structure below may be *weaker* than the published theorem, but never
stronger, so it is implied by Theorem 1.6. The only additions are the harmless
hypotheses `0 < d`, `0 < K`, `0 < N`, `0 < V` (in KKL, `ℕ = {1,2,…}`) and
`P_j ≠ P_{j'}` for `j ≠ j'`. The last one makes `d_{jj'} = deg(P_j - P_{j'})`
unambiguous, and the application in `templates.tex` Lemma 7.1 satisfies it.

Conventions as in KKL §2:

* `[N] = {1,…,N}`, `[±M] = {-M,…,M}`.
* `Δ'_{(h,h')} f(x) = f(x+h) · conj f(x+h')`.
* `‖f‖^{2^s}_{E₁,…,E_s} = 𝔼_{h₁,h₁'∈E₁} ⋯ 𝔼_{h_s,h_s'∈E_s} ∑_x Δ'_{(h₁,h₁'),…,(h_s,h_s')} f(x)`.
* A multiset `v·[±M]` is the image of `[±M]` under `m ↦ m v`, so averaging over
  it is averaging over `m ∈ [±M]`. The exponent `{…}^t` repeats each multiset
  `t` times. Here this is the index type `{j' // j' ≠ j} × Fin t`.

## Leng–Sah–Sawhney Theorem 1.2 and Leng Theorem 4: no Lean structure

* `arXiv:2402.17994v3`, Theorem 1.2 (label `thm:main`): the `U^{s+1}[N]`
  inverse theorem with quasi-polynomial bounds.
* `arXiv:2312.10772v5`, Theorem 4 (label `t:mainresult1`): quantitative
  equidistribution of multiparameter nilsequences.

Both quantify over nilmanifolds `G/Γ` with rational Mal'cev bases of given
complexity, Lipschitz functions for the induced metric, and polynomial
sequences adapted to filtrations. Mathlib v4.28.0 has none of these objects
(see `AUDIT.md` §5).

A structure with an abstract placeholder for "nilsequences of complexity `M`"
would not be a faithful statement of either theorem. Depending on the
placeholder it would be trivially true or unsatisfiable, so it would certify
nothing. **No theorem in this library depends on LSS or Leng.** Every result
of `templates.tex` that uses them is reported as *not formalized* in
`FORMALIZATION.md`.
-/

open Finset BigOperators

namespace PolySzemeredi

/-! ### Elementary objects for KKL -/

/-- The box `[N]^D = {1,…,N}^D ⊆ ℤ^D`. -/
def boxN (D N : ℕ) : Set (Fin D → ℤ) := {x | ∀ a, 1 ≤ x a ∧ x a ≤ N}

/-- `[±M] = {-M,…,M}`. -/
def pmInterval (M : ℕ) : Finset ℤ := Icc (-(M : ℤ)) M

/-- The vector polynomial `P_j(z) = ∑_{i ≤ d} β_{ji} z^i ∈ ℤ^D[z]`. -/
def vecPoly {D d : ℕ} (β : Fin (d + 1) → Fin D → ℤ) (z : ℤ) : Fin D → ℤ :=
  ∑ i : Fin (d + 1), z ^ (i : ℕ) • β i

/-- `deg(P_j - P_{j'})`: the largest index at which the coefficients differ
(only used when the polynomials differ). -/
def degDiff {D d : ℕ} (β β' : Fin (d + 1) → Fin D → ℤ) : Fin (d + 1) :=
  (univ.filter fun i : Fin (d + 1) => β i ≠ β' i).sup id

/-- The KKL counting operator
`∑_{x ∈ ℤ^D} 𝔼_{z ∈ [K]} ∏_{j=0}^{ℓ} f_j(x + P_j(z))` (with `P_0 = 0`). -/
noncomputable def kklCount {D d ℓ : ℕ} (K : ℕ) (β : Fin (ℓ + 1) → Fin (d + 1) → Fin D → ℤ)
    (f : Fin (ℓ + 1) → (Fin D → ℤ) → ℂ) : ℂ :=
  ∑ᶠ x : Fin D → ℤ, (1 / (K : ℂ)) *
    ∑ z ∈ Icc (1 : ℤ) K, ∏ j, f j (x + vecPoly (β j) z)

/-- The `2^s`-th power of the box norm of `f` along the multisets
`v_i · [±M_i]`, `i ∈ ι` (KKL eq. (19)). -/
noncomputable def boxPow {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (Fin D → ℤ) → ℂ) (v : ι → Fin D → ℤ) (M : ι → ℕ) : ℂ :=
  let S : Finset (ι → ℤ) := Fintype.piFinset fun i => pmInterval (M i)
  (1 / ((S.card : ℂ) ^ 2)) * ∑ h ∈ S, ∑ h' ∈ S, ∑ᶠ x : Fin D → ℤ,
    ∏ ω : ι → Bool,
      (if (univ.filter fun i => ω i = true).card % 2 = 0 then id else star)
        (f (x + ∑ i, (if ω i then h' i else h i) • v i))

/-- **Kravitz–Kuca–Leng, Theorem 1.6** (`arXiv:2407.08636v3`), as an explicit
hypothesis. `t` depends only on `(d, ℓ)` and `C` only on `(d, ℓ, D, T)`. -/
structure KKLTheorem16 : Prop where
  bound : ∀ d ℓ D : ℕ, ∀ T : ℝ, 0 < d → 0 < T →
    ∃ t : ℕ, 0 < t ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (K N V : ℕ) (δ : ℝ), 0 < K → 0 < N → 0 < V → 0 < δ →
    C * δ ^ (-C) ≤ K → (K : ℝ) ≤ T * ((N : ℝ) / V) ^ (1 / (d : ℝ)) →
    ∀ β : Fin (ℓ + 1) → Fin (d + 1) → Fin D → ℤ,
      β 0 = 0 → (∀ j i a, |β j i a| ≤ V) → (∀ j j', j ≠ j' → β j ≠ β j') →
    ∀ f : Fin (ℓ + 1) → (Fin D → ℤ) → ℂ,
      (∀ j x, ‖f j x‖ ≤ 1) → (∀ j x, x ∉ boxN D N → f j x = 0) →
      δ * (N : ℝ) ^ D ≤ ‖kklCount K β f‖ →
      ∀ j, (1 / C) * δ ^ C * (N : ℝ) ^ D ≤
        (boxPow (f j)
          (fun p : {j' // j' ≠ j} × Fin t =>
            β j (degDiff (β j) (β p.1.1)) - β p.1.1 (degDiff (β j) (β p.1.1)))
          (fun p => K ^ (degDiff (β j) (β p.1.1) : ℕ))).re

end PolySzemeredi
