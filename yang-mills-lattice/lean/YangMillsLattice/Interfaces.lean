import YangMillsLattice.Kernels

/-!
# External interfaces (YangMillsLattice)

Results not available in Mathlib are packaged here **as explicit `structure` hypotheses** and
are never postulated. A theorem that consumes one of these structures proves its conclusion
*for every* instance of the structure. Nothing is claimed about which concrete objects inhabit
it, beyond the cited literature, and each docstring says what is cited.

Status key used below:
* **classical** — a textbook theorem, with a precise citation;
* **paper-internal** — a lemma of one of the audited manuscripts. These were checked by hand
  in `AUDIT.md` but are *not* machine-checked; they are listed separately so the
  trust boundary is visible.
-/

open Matrix
open scoped InnerProductSpace

namespace YangMillsLattice

/-- Marker proposition confirming scaffold compilation without axioms. -/
theorem scaffold_ok : True := trivial

/-! ## `NeutralMode.tex`, §2: the Hilbert-space realisation behind Theorem 2.1 -/

/-- **Hilbert-space realisation of the tilted Gaussian superposition** (`NeutralMode.tex`,
proof of Theorem 2.1, l.377–428), on a finite sample space `ι`.

The paper takes `Φ_u = h_u ⊗ ⨂_{j≤m} φ_{x_j(u)}` in
`𝓗 = (Gram space of H) ⊗ L²(ℝ^D)^{⊗m}`, where `φ_x(z) = c_D e^{-|z-x|²}`,
`Q_± = I ⊗ ⨂_j (I ± s A_j)` and `A_j = A_{f_j}` is the operator of Lemma 2.2. The fields
record exactly the consequences of that construction that the proof uses.

Ingredients and their status:
* `gram`, `gram_minus`, `gram_plus`: the Gram (Moore–Aronszajn/Kolmogorov) realisation of the
  PSD kernel `H` (N. Aronszajn, *Theory of reproducing kernels*, Trans. AMS 68 (1950),
  §I.2) and inner products in Hilbert tensor products (M. Reed, B. Simon, *Methods of Modern
  Mathematical Physics I*, §II.4). — **classical**.
* `Qm_symm`, `Qm_nonneg`, `Qm_rightInv`, `inverse_domination`: `Q_-` is a bounded,
  self-adjoint, strictly positive operator, and `Q_-^{-1} ⪯ (1 - s²B₀²)^{-m} Q_+`. The scalar
  inequality `(1-sx)^{-1} ≤ (1-s²B₀²)^{-1}(1+sx)` on `[-B₀,B₀]` is machine-checked in
  `GaussianSuperposition.inv_one_sub_le`, and in the joint eigenbasis in
  `GaussianSuperposition.diagonal_inverse_domination`. The passage to commuting bounded
  self-adjoint operators on a tensor product uses the spectral theorem (Reed–Simon I,
  Thm VII.3, and §VIII.10 for tensor products). — **classical**.
* `kst_wide`: `k_* ⪯ 2^{D/2} k` for `k_*(x,y) = e^{-|x-y|²/4}`, `k(x,y) = e^{-|x-y|²/2}`. The
  Fourier densities have ratio `2^{D/2} e^{-|ξ|²/2} ≤ 2^{D/2}` (Bochner's theorem; e.g.
  W. Rudin, *Fourier Analysis on Groups*, §1.4.3). Positivity of Gaussian kernels — the same
  reference. — **classical**.
* `approx`: `|⟨φ_{x_j u}, A_j φ_{x_j v}⟩ - ½(f_j u + f_j v) k_j(u,v)| ≤ ε k_{*,j}(u,v)` with
  `‖A_j‖ ≤ B₀(D,L,ε)` — `NeutralMode.tex` **Lemma 2.2** (l.329–373). **Paper-internal**;
  re-derived by hand in `AUDIT.md` §1.2 (it uses Arzelà–Ascoli and Fourier uniqueness for
  finite measures). -/
structure GaussianTiltRealization (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ι : Type*) [Fintype ι] (m : ℕ) (f : Fin m → ι → ℝ) (κ ε s B₀ : ℝ) where
  /-- Residual kernel `H` (pointwise nonnegative, PSD). -/
  H : Matrix ι ι ℝ
  /-- Pulled-back Gaussian kernels `k(x_j u, x_j v)`. -/
  k : Fin m → Matrix ι ι ℝ
  /-- Pulled-back wide Gaussian kernels `k_*(x_j u, x_j v)`. -/
  kst : Fin m → Matrix ι ι ℝ
  /-- Matrix elements `⟨φ_{x_j u}, A_j φ_{x_j v}⟩` of the operators of Lemma 2.2. -/
  a : Fin m → Matrix ι ι ℝ
  /-- The vectors `Φ_u`. -/
  Φ : ι → E
  /-- `Q_- = I ⊗ ⨂_j (I - s A_j)`. -/
  Qm : E →ₗ[ℝ] E
  /-- `Q_+ = I ⊗ ⨂_j (I + s A_j)`. -/
  Qp : E →ₗ[ℝ] E
  /-- `Q_-^{-1}`. -/
  Rinv : E →ₗ[ℝ] E
  H_posSemidef : H.PosSemidef
  H_nonneg : ∀ u v, 0 ≤ H u v
  k_posSemidef : ∀ j, (k j).PosSemidef
  k_nonneg : ∀ j u v, 0 ≤ k j u v
  kst_posSemidef : ∀ j, (kst j).PosSemidef
  kst_nonneg : ∀ j u v, 0 ≤ kst j u v
  kst_wide : ∀ j, (κ • k j - kst j).PosSemidef
  approx : ∀ j u v, |a j u v - (f j u + f j v) / 2 * k j u v| ≤ ε * kst j u v
  gram : ∀ u v, ⟪Φ u, Φ v⟫_ℝ = H u v * ∏ j, k j u v
  gram_minus : ∀ u v, ⟪Φ u, Qm (Φ v)⟫_ℝ = H u v * ∏ j, (k j u v - s * a j u v)
  gram_plus : ∀ u v, ⟪Φ u, Qp (Φ v)⟫_ℝ = H u v * ∏ j, (k j u v + s * a j u v)
  Qm_symm : ∀ x y, ⟪x, Qm y⟫_ℝ = ⟪Qm x, y⟫_ℝ
  Qm_nonneg : ∀ x, 0 ≤ ⟪x, Qm x⟫_ℝ
  Qm_rightInv : ∀ y, Qm (Rinv y) = y
  inverse_domination : ∀ y, ⟪y, Rinv y⟫_ℝ ≤ ((1 - s ^ 2 * B₀ ^ 2)⁻¹) ^ m * ⟪y, Qp y⟫_ℝ

end YangMillsLattice
