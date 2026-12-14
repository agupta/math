import YangMillsLattice.Interfaces

/-!
# Positive Gaussian superpositions vs. empirical means (`NeutralMode.tex`, §2)

This file machine-checks the finite-dimensional core of **Theorem 2.1** of `NeutralMode.tex`
(l.295–310, proof l.375–428).

## The statement in the paper

`K(u,v) = H(u,v) ∏_{j≤m} k(x_j u, x_j v)` with `k(x,y) = exp(-|x-y|²/2)` and `H` pointwise
nonnegative and positive semidefinite. If the empirical means of `L`-Lipschitz
`f_j : ℝ^D → [-1,1]` are `≥ η` on `A` and `≤ -η` on `B`, then for `F, G` supported on `A, B`,
`|⟨F,KG⟩| ≤ e^{-am} ⟨|F|,K|F|⟩^{1/2} ⟨|G|,K|G|⟩^{1/2}` with `a = a(D,L,η) > 0`.

## What is proved here (all with no extra axioms)

The proof in the paper has three layers:

1. **Kernel expansion (2.4)** (`tilt_kernel_bound`). After Lemma 2.2 gives matrix elements
   `a_j` of a bounded operator with `|a_j - b_j k_j| ≤ ε k_{*,j}` and `k_* ⪯ κ k`
   (`κ = 2^{D/2}`), the tilted form satisfies
   `⟨F, K⁻ F⟩ ≤ e^{-sηm} (1 + κ s ε e^s)^m ⟨F, K F⟩`
   for `F ≥ 0` supported on `A`. Proved here for a finite sample space by subset expansion,
   the pointwise bound `∏_{j∉R}(1 - s b_j) ≤ e^{-sηm + s|R|}`, and the Schur product theorem.
2. **Abstract tilt** (`abstract_tilt`). In any real inner product space, Cauchy–Schwarz for the
   PSD form `⟨·, Q₋ ·⟩` together with `Q₋⁻¹ ⪯ c Q₊` gives `|⟨Φ,Ψ⟩| ≤ ρ √c ‖Φ‖ ‖Ψ‖`.
3. **Scalar calculus and exponent bookkeeping** (`inv_one_sub_le`,
   `prod_inv_one_sub_le`, `exists_tilt_parameter`). These give the explicit exponent
   `a = s η / 4`.

The assembled finite-sample statement is `tensor_exponential_separation`. It takes the
Hilbert-space realisation of the paper's §2.2 as the explicit hypothesis structure
`GaussianTiltRealization` (`Interfaces.lean`).

A second part machine-checks the **variational transfer-gap upper bound** of §7
(l.1070–1092): the covariance identity for stationary indicators, spectral decay on an
invariant subspace orthogonal to the ground state, and `E ≤ ε / (v n)`.

A third part machine-checks the elementary plaquette estimates of §3 (l.461–468, l.711):
`cos θ ≤ e^{-θ²/2}` on `[0, π/2]`, `u_p = cos^{2p+1} θ ≤ e^{-pθ²}` on `[0, π]`,
`1 - w^n ≤ n(1-w)` on `[-1,1]`, and the Bernoulli lower bound.
-/

open Matrix Finset Real
open scoped Matrix InnerProductSpace
open MeasureTheory

namespace YangMillsLattice
namespace GaussianSuperposition

variable {ι : Type*} [Fintype ι]

/-! ### Elementary pointwise estimates -/

/-- `∏_{j∈S} (1 - s b_j) ≤ exp(-s ∑_{j∈S} b_j)` when every factor is nonnegative. -/
theorem prod_one_sub_le_exp {J : Type*} (S : Finset J) (b : J → ℝ) (s : ℝ)
    (h : ∀ j ∈ S, 0 ≤ 1 - s * b j) :
    ∏ j ∈ S, (1 - s * b j) ≤ exp (-(s * ∑ j ∈ S, b j)) := by
  calc ∏ j ∈ S, (1 - s * b j) ≤ ∏ j ∈ S, exp (-(s * b j)) :=
        Finset.prod_le_prod h fun j _ => Real.one_sub_le_exp_neg _
    _ = exp (-(s * ∑ j ∈ S, b j)) := by
        rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- Pointwise core of (2.4): removing the error coordinates `R` costs at most `e^{s|R|}`. -/
theorem prod_compl_le {m : ℕ} (b : Fin m → ℝ) (R : Finset (Fin m)) {s η : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hb : ∀ j, |b j| ≤ 1) (hsum : η * m ≤ ∑ j, b j) :
    ∏ j ∈ univ \ R, (1 - s * b j) ≤ exp (-(s * η * m) + s * R.card) := by
  have hfac : ∀ j ∈ univ \ R, 0 ≤ 1 - s * b j := by
    intro j _
    have h1 : s * b j ≤ 1 := by
      have := abs_le.mp (hb j)
      nlinarith [this.1, this.2]
    linarith
  refine (prod_one_sub_le_exp _ b s hfac).trans (Real.exp_le_exp.mpr ?_)
  have hsplit : ∑ j ∈ univ \ R, b j + ∑ j ∈ R, b j = ∑ j, b j :=
    Finset.sum_sdiff (Finset.subset_univ R)
  have hR : ∑ j ∈ R, b j ≤ R.card := by
    calc ∑ j ∈ R, b j ≤ ∑ _j ∈ R, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (abs_le.mp (hb j)).2
      _ = R.card := by simp
  nlinarith [hsplit, hR, hsum]

/-! ### The kernel expansion (2.4) -/

/-- The tilted kernel `H ∏_j (k_j - s a_j)` (matrix elements of `I ⊗ ⨂_j (I - s A_j)`). -/
def tiltedKernel {m : ℕ} (H : Matrix ι ι ℝ) (k a : Fin m → Matrix ι ι ℝ) (s : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun u v => H u v * ∏ j, (k j u v - s * a j u v)

/-- The superposition kernel `K = H ∏_j k_j`. -/
def superKernel {m : ℕ} (H : Matrix ι ι ℝ) (k : Fin m → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun u v => H u v * ∏ j, k j u v

/-- Error kernel attached to a set `R` of coordinates using the wide Gaussian `k_*`. -/
def errorKernel {m : ℕ} (H : Matrix ι ι ℝ) (k kst : Fin m → Matrix ι ι ℝ)
    (R : Finset (Fin m)) : Matrix ι ι ℝ :=
  Matrix.of fun u v => H u v * ((∏ j ∈ R, kst j u v) * ∏ j ∈ univ \ R, k j u v)

/-- `H ∏_{R} k_* ∏_{Rᶜ} k ⪯ κ^{|R|} H ∏ k` (Schur product theorem and `k_* ⪯ κ k`). -/
theorem errorKernel_le {m : ℕ} (H : Matrix ι ι ℝ) (k kst : Fin m → Matrix ι ι ℝ) {κ : ℝ}
    (hH : H.PosSemidef) (hk : ∀ j, (k j).PosSemidef) (hkst : ∀ j, (kst j).PosSemidef)
    (hwide : ∀ j, (κ • k j - kst j).PosSemidef) (R : Finset (Fin m)) :
    ((κ ^ R.card) • superKernel H k - errorKernel H k kst R).PosSemidef := by
  have h1 := hprod_posSemidef (univ \ R) k (fun j _ => hk j)
  have h2 := hprod_sub_posSemidef R (fun j => κ • k j) kst (fun j _ => hkst j)
    (fun j _ => hwide j)
  have h3 := posSemidef_hadamard (posSemidef_hadamard hH h1) h2
  convert h3 using 1
  ext u v
  have hsplit : (∏ j ∈ univ \ R, k j u v) * ∏ j ∈ R, k j u v = ∏ j, k j u v :=
    Finset.prod_sdiff (Finset.subset_univ R)
  have hpow : ∏ j ∈ R, (κ • k j) u v = κ ^ R.card * ∏ j ∈ R, k j u v := by
    simp [Matrix.smul_apply, Finset.prod_mul_distrib, Finset.prod_const]
  simp only [superKernel, errorKernel, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, hadamard_apply, hprod_apply, ← hsplit]
  simp only [Matrix.smul_apply, smul_eq_mul] at hpow
  rw [hpow]
  ring

/-- **Kernel expansion, NeutralMode (2.4)**, finite-sample form.

Hypotheses mirror l.387–417: `H` is PSD and pointwise `≥ 0`; `k_j, k_{*,j}` are PSD and
pointwise `≥ 0` with `k_{*,j} ⪯ κ k_j`; Lemma 2.2 gives `|a_j - b_j k_j| ≤ ε k_{*,j}` with
`b_j(u,v) = (f_j u + f_j v)/2`; `|f_j| ≤ 1`; the empirical mean is `≥ η` on `A`; and
`F ≥ 0` vanishes off `A`. -/
theorem tilt_kernel_bound {m : ℕ}
    (H : Matrix ι ι ℝ) (k kst a : Fin m → Matrix ι ι ℝ) (f : Fin m → ι → ℝ)
    (A : Finset ι) (F : ι → ℝ) {s ε η κ : ℝ}
    (hH : H.PosSemidef) (hHnn : ∀ u v, 0 ≤ H u v)
    (hk : ∀ j, (k j).PosSemidef) (hknn : ∀ j u v, 0 ≤ k j u v)
    (hkst : ∀ j, (kst j).PosSemidef) (hkstnn : ∀ j u v, 0 ≤ kst j u v)
    (hwide : ∀ j, (κ • k j - kst j).PosSemidef)
    (happrox : ∀ j u v, |a j u v - (f j u + f j v) / 2 * k j u v| ≤ ε * kst j u v)
    (hf : ∀ j u, |f j u| ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsep : ∀ u ∈ A, η * m ≤ ∑ j, f j u)
    (hF : ∀ u, 0 ≤ F u) (hFA : ∀ u, u ∉ A → F u = 0) :
    qf (tiltedKernel H k a s) F ≤
      exp (-(s * η * m)) * (1 + κ * s * ε * exp s) ^ m * qf (superKernel H k) F := by
  classical
  -- coefficient of the error kernel indexed by `R`
  set c : Finset (Fin m) → ℝ := fun R => (s * ε) ^ R.card * exp (-(s * η * m) + s * R.card)
    with hc
  have hc0 : ∀ R, 0 ≤ c R := fun R => by positivity
  -- Step 1: pointwise bound on `A × A`, hence everywhere after weighting by `F u F v`.
  have hpt : ∀ u v, F u * tiltedKernel H k a s u v * F v ≤
      ∑ R ∈ (univ : Finset (Fin m)).powerset, c R * (F u * errorKernel H k kst R u v * F v) := by
    intro u v
    by_cases huv : u ∈ A ∧ v ∈ A
    · obtain ⟨hu, hv⟩ := huv
      set b : Fin m → ℝ := fun j => (f j u + f j v) / 2 with hb
      have hbabs : ∀ j, |b j| ≤ 1 := by
        intro j
        have h1 := abs_le.mp (hf j u); have h2 := abs_le.mp (hf j v)
        rw [abs_le]; constructor <;> simp only [hb] <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hbsum : η * m ≤ ∑ j, b j := by
        have h1 := hsep u hu; have h2 := hsep v hv
        have : ∑ j, b j = ((∑ j, f j u) + ∑ j, f j v) / 2 := by
          simp only [hb, ← Finset.sum_div, Finset.sum_add_distrib]
        rw [this]; linarith
      set g : Fin m → ℝ := fun j => (1 - s * b j) * k j u v with hg
      set e : Fin m → ℝ := fun j => (k j u v - s * a j u v) - g j with he
      have hgnn : ∀ j, 0 ≤ g j := fun j => by
        have h1 : s * b j ≤ 1 := by
          have := abs_le.mp (hbabs j); nlinarith [this.1, this.2]
        exact mul_nonneg (by linarith) (hknn j u v)
      have heabs : ∀ j, |e j| ≤ s * ε * kst j u v := by
        intro j
        have : e j = -s * (a j u v - b j * k j u v) := by simp only [he, hg]; ring
        rw [this, abs_mul, abs_neg, abs_of_nonneg hs0, mul_assoc]
        exact mul_le_mul_of_nonneg_left (happrox j u v) hs0
      have hexp : ∏ j, (k j u v - s * a j u v) =
          ∑ R ∈ (univ : Finset (Fin m)).powerset, (∏ j ∈ R, e j) * ∏ j ∈ univ \ R, g j := by
        rw [← Finset.prod_add]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [he]; ring
      have hterm : ∀ R ∈ (univ : Finset (Fin m)).powerset,
          (∏ j ∈ R, e j) * ∏ j ∈ univ \ R, g j ≤
            c R * ((∏ j ∈ R, kst j u v) * ∏ j ∈ univ \ R, k j u v) := by
        intro R _
        have hgprod : 0 ≤ ∏ j ∈ univ \ R, g j := Finset.prod_nonneg fun j _ => hgnn j
        have h1 : (∏ j ∈ R, e j) * ∏ j ∈ univ \ R, g j ≤
            |∏ j ∈ R, e j| * ∏ j ∈ univ \ R, g j :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hgprod
        have h2 : |∏ j ∈ R, e j| ≤ (s * ε) ^ R.card * ∏ j ∈ R, kst j u v := by
          rw [Finset.abs_prod]
          calc ∏ j ∈ R, |e j| ≤ ∏ j ∈ R, (s * ε * kst j u v) :=
                Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j _ => heabs j
            _ = (s * ε) ^ R.card * ∏ j ∈ R, kst j u v := by
                rw [Finset.prod_mul_distrib, Finset.prod_const]
        have h3 : ∏ j ∈ univ \ R, g j =
            (∏ j ∈ univ \ R, (1 - s * b j)) * ∏ j ∈ univ \ R, k j u v := by
          simp only [hg, Finset.prod_mul_distrib]
        have h4 := prod_compl_le b R hs0 hs1 hbabs hbsum
        have hkp : 0 ≤ ∏ j ∈ univ \ R, k j u v := Finset.prod_nonneg fun j _ => hknn j u v
        have hkstp : 0 ≤ ∏ j ∈ R, kst j u v := Finset.prod_nonneg fun j _ => hkstnn j u v
        have hone : 0 ≤ ∏ j ∈ univ \ R, (1 - s * b j) := by
          rw [h3] at hgprod
          by_cases hz : ∏ j ∈ univ \ R, k j u v = 0
          · exact Finset.prod_nonneg fun j _ => by
              have := abs_le.mp (hbabs j); nlinarith [this.1, this.2]
          · exact nonneg_of_mul_nonneg_left hgprod (lt_of_le_of_ne hkp (Ne.symm hz))
        calc (∏ j ∈ R, e j) * ∏ j ∈ univ \ R, g j
            ≤ |∏ j ∈ R, e j| * ∏ j ∈ univ \ R, g j := h1
          _ ≤ ((s * ε) ^ R.card * ∏ j ∈ R, kst j u v) *
                ((∏ j ∈ univ \ R, (1 - s * b j)) * ∏ j ∈ univ \ R, k j u v) := by
              rw [h3] at hgprod ⊢
              exact mul_le_mul_of_nonneg_right h2 hgprod
          _ ≤ ((s * ε) ^ R.card * ∏ j ∈ R, kst j u v) *
                (exp (-(s * η * m) + s * R.card) * ∏ j ∈ univ \ R, k j u v) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_right h4 hkp
          _ = c R * ((∏ j ∈ R, kst j u v) * ∏ j ∈ univ \ R, k j u v) := by
              simp only [hc]; ring
      have hFuv : 0 ≤ F u * H u v * F v := by
        have := hF u; have := hF v; have := hHnn u v; positivity
      calc F u * tiltedKernel H k a s u v * F v
          = (F u * H u v * F v) * ∏ j, (k j u v - s * a j u v) := by
            simp only [tiltedKernel, Matrix.of_apply]; ring
        _ = (F u * H u v * F v) *
              ∑ R ∈ (univ : Finset (Fin m)).powerset, (∏ j ∈ R, e j) * ∏ j ∈ univ \ R, g j := by
            rw [hexp]
        _ ≤ (F u * H u v * F v) * ∑ R ∈ (univ : Finset (Fin m)).powerset,
              c R * ((∏ j ∈ R, kst j u v) * ∏ j ∈ univ \ R, k j u v) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hFuv
        _ = ∑ R ∈ (univ : Finset (Fin m)).powerset,
              c R * (F u * errorKernel H k kst R u v * F v) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun R _ => ?_
            simp only [errorKernel, Matrix.of_apply]; ring
    · -- one of `F u`, `F v` vanishes
      have h0 : F u * F v = 0 := by
        rcases not_and_or.mp huv with h | h
        · rw [hFA u h, zero_mul]
        · rw [hFA v h, mul_zero]
      have hlhs : F u * tiltedKernel H k a s u v * F v = 0 := by
        calc F u * tiltedKernel H k a s u v * F v
            = (F u * F v) * tiltedKernel H k a s u v := by ring
          _ = 0 := by rw [h0, zero_mul]
      rw [hlhs]
      refine Finset.sum_nonneg fun R _ => ?_
      have hE : 0 ≤ errorKernel H k kst R u v := by
        simp only [errorKernel, Matrix.of_apply]
        exact mul_nonneg (hHnn u v) (mul_nonneg (Finset.prod_nonneg fun j _ => hkstnn j u v)
          (Finset.prod_nonneg fun j _ => hknn j u v))
      have := hF u; have := hF v; have := hc0 R
      positivity
  -- Step 2: sum and swap.
  have hsum : qf (tiltedKernel H k a s) F ≤
      ∑ R ∈ (univ : Finset (Fin m)).powerset, c R * qf (errorKernel H k kst R) F := by
    calc qf (tiltedKernel H k a s) F
        ≤ ∑ u, ∑ v, ∑ R ∈ (univ : Finset (Fin m)).powerset,
            c R * (F u * errorKernel H k kst R u v * F v) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
      _ = ∑ R ∈ (univ : Finset (Fin m)).powerset, c R * qf (errorKernel H k kst R) F := by
          simp only [qf, Finset.mul_sum]
          calc ∑ u, ∑ v, ∑ R ∈ (univ : Finset (Fin m)).powerset,
                c R * (F u * errorKernel H k kst R u v * F v)
              = ∑ u, ∑ R ∈ (univ : Finset (Fin m)).powerset, ∑ v,
                  c R * (F u * errorKernel H k kst R u v * F v) :=
                Finset.sum_congr rfl fun u _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
  -- Step 3: Schur comparison of each error kernel with `K`.
  have hcmp : ∀ R, qf (errorKernel H k kst R) F ≤ κ ^ R.card * qf (superKernel H k) F := by
    intro R
    have := qf_le_of_posSemidef_sub (errorKernel_le H k kst hH hk hkst hwide R) F
    rwa [qf_smul] at this
  -- Step 4: resum the binomial series.
  have hbin : ∑ R ∈ (univ : Finset (Fin m)).powerset, c R * κ ^ R.card =
      exp (-(s * η * m)) * (1 + κ * s * ε * exp s) ^ m := by
    have hterm : ∀ R : Finset (Fin m), c R * κ ^ R.card =
        exp (-(s * η * m)) * ((κ * s * ε * exp s) ^ R.card *
          1 ^ ((univ : Finset (Fin m)).card - R.card)) := by
      intro R
      simp only [hc, one_pow, mul_one, Real.exp_add]
      rw [show s * (R.card : ℝ) = (R.card : ℝ) * s by ring, Real.exp_nat_mul]
      ring
    rw [Finset.sum_congr rfl fun R _ => hterm R, ← Finset.mul_sum,
      Finset.sum_pow_mul_eq_add_pow, Finset.card_univ, Fintype.card_fin, add_comm 1]
  calc qf (tiltedKernel H k a s) F
      ≤ ∑ R ∈ (univ : Finset (Fin m)).powerset, c R * qf (errorKernel H k kst R) F := hsum
    _ ≤ ∑ R ∈ (univ : Finset (Fin m)).powerset, c R * (κ ^ R.card * qf (superKernel H k) F) :=
        Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hcmp R) (hc0 R)
    _ = (∑ R ∈ (univ : Finset (Fin m)).powerset, c R * κ ^ R.card) *
          qf (superKernel H k) F := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun R _ => ?_
        ring
    _ = exp (-(s * η * m)) * (1 + κ * s * ε * exp s) ^ m * qf (superKernel H k) F := by
        rw [hbin]

/-! ### Abstract tilt: Cauchy–Schwarz with an inverse-dominated positive operator -/

section AbstractTilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz for the positive semidefinite symmetric bilinear form `(x,z) ↦ ⟪x, Q z⟫`. -/
theorem inner_map_sq_le (Q : E →ₗ[ℝ] E) (hsymm : ∀ x y, ⟪x, Q y⟫_ℝ = ⟪Q x, y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, Q x⟫_ℝ) (x z : E) :
    ⟪x, Q z⟫_ℝ ^ 2 ≤ ⟪x, Q x⟫_ℝ * ⟪z, Q z⟫_ℝ := by
  have hzx : ⟪z, Q x⟫_ℝ = ⟪x, Q z⟫_ℝ := by rw [hsymm, real_inner_comm]
  have h : ∀ t : ℝ, 0 ≤ ⟪z, Q z⟫_ℝ * (t * t) + (2 * ⟪x, Q z⟫_ℝ) * t + ⟪x, Q x⟫_ℝ := by
    intro t
    have h0 := hpos (x + t • z)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hzx] at h0
    nlinarith [h0]
  have hd := discrim_le_zero h
  simp only [discrim] at hd
  nlinarith [hd]

/-- **Abstract tilt** (NeutralMode, l.421–428). If `Q₋` is a positive symmetric operator with
right inverse `R` dominated by `c Q₊`, and the two tilted quadratic forms are at most `ρ` times
the squared norms, then `⟪Φ,Ψ⟫² ≤ ρ² c ‖Φ‖² ‖Ψ‖²`. -/
theorem abstract_tilt (Qm Qp Rinv : E →ₗ[ℝ] E) {c ρ : ℝ}
    (hsymm : ∀ x y, ⟪x, Qm y⟫_ℝ = ⟪Qm x, y⟫_ℝ) (hpos : ∀ x, 0 ≤ ⟪x, Qm x⟫_ℝ)
    (hR : ∀ y, Qm (Rinv y) = y) (hdom : ∀ y, ⟪y, Rinv y⟫_ℝ ≤ c * ⟪y, Qp y⟫_ℝ)
    (hc : 0 ≤ c) {Φ Ψ : E} (hΦ : ⟪Φ, Qm Φ⟫_ℝ ≤ ρ * ‖Φ‖ ^ 2)
    (hΨ : ⟪Ψ, Qp Ψ⟫_ℝ ≤ ρ * ‖Ψ‖ ^ 2) :
    ⟪Φ, Ψ⟫_ℝ ^ 2 ≤ ρ ^ 2 * c * (‖Φ‖ ^ 2 * ‖Ψ‖ ^ 2) := by
  have h1 : ⟪Φ, Ψ⟫_ℝ = ⟪Φ, Qm (Rinv Ψ)⟫_ℝ := by rw [hR]
  have h2 : ⟪Rinv Ψ, Qm (Rinv Ψ)⟫_ℝ = ⟪Ψ, Rinv Ψ⟫_ℝ := by rw [hR, real_inner_comm]
  have hcs := inner_map_sq_le Qm hsymm hpos Φ (Rinv Ψ)
  rw [← h1, h2] at hcs
  have hposy : 0 ≤ ⟪Ψ, Rinv Ψ⟫_ℝ := by rw [← h2]; exact hpos _
  calc ⟪Φ, Ψ⟫_ℝ ^ 2 ≤ ⟪Φ, Qm Φ⟫_ℝ * ⟪Ψ, Rinv Ψ⟫_ℝ := hcs
    _ ≤ (ρ * ‖Φ‖ ^ 2) * (c * (ρ * ‖Ψ‖ ^ 2)) :=
        mul_le_mul hΦ ((hdom Ψ).trans (mul_le_mul_of_nonneg_left hΨ hc)) hposy
          ((hpos Φ).trans hΦ)
    _ = ρ ^ 2 * c * (‖Φ‖ ^ 2 * ‖Ψ‖ ^ 2) := by ring

end AbstractTilt

/-! ### Scalar calculus for `Q₋⁻¹ ⪯ (1 - s²B₀²)^{-m} Q₊` (l.421–423) -/

/-- `(1 - s x)⁻¹ ≤ (1 - s²B²)⁻¹ (1 + s x)` for `|x| ≤ B`, `0 ≤ s`, `s B < 1`. -/
theorem inv_one_sub_le {s x B : ℝ} (hs : 0 ≤ s) (hx : |x| ≤ B) (hsB : s * B < 1) :
    (1 - s * x)⁻¹ ≤ (1 - s ^ 2 * B ^ 2)⁻¹ * (1 + s * x) := by
  have hB : 0 ≤ B := (abs_nonneg x).trans hx
  have hsx : |s * x| ≤ s * B := by
    rw [abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left hx hs
  have hsx2 : (s * x) ^ 2 ≤ (s * B) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (mul_nonneg hs hB)]; exact hsx
  have h1 : 0 < 1 - s * x := by have := (abs_le.mp hsx).2; linarith
  have hsB0 : 0 ≤ s * B := mul_nonneg hs hB
  have h2 : 0 < 1 - s ^ 2 * B ^ 2 := by nlinarith
  rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ h1 h2]
  nlinarith [hsx2]

/-- Tensorised scalar calculus: `∏ⱼ (1 - s tⱼ)⁻¹ ≤ (1 - s²B²)^{-m} ∏ⱼ (1 + s tⱼ)`. -/
theorem prod_inv_one_sub_le {m : ℕ} (t : Fin m → ℝ) {s B : ℝ} (hs : 0 ≤ s)
    (ht : ∀ j, |t j| ≤ B) (hsB : s * B < 1) :
    (∏ j, (1 - s * t j))⁻¹ ≤ ((1 - s ^ 2 * B ^ 2)⁻¹) ^ m * ∏ j, (1 + s * t j) := by
  have hpos : ∀ j, 0 < 1 - s * t j := fun j => by
    have hB : 0 ≤ B := (abs_nonneg _).trans (ht j)
    have : |s * t j| ≤ s * B := by
      rw [abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left (ht j) hs
    have := (abs_le.mp this).2; linarith
  rw [← Finset.prod_inv_distrib]
  calc ∏ j, (1 - s * t j)⁻¹ ≤ ∏ j, ((1 - s ^ 2 * B ^ 2)⁻¹ * (1 + s * t j)) :=
        Finset.prod_le_prod (fun j _ => (inv_pos.mpr (hpos j)).le)
          fun j _ => inv_one_sub_le hs (ht j) hsB
    _ = ((1 - s ^ 2 * B ^ 2)⁻¹) ^ m * ∏ j, (1 + s * t j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Inverse domination in a joint eigenbasis.** If `Q_±` act diagonally with eigenvalues
`∏ⱼ (1 ± s t_{i,j})`, `|t_{i,j}| ≤ B`, then `⟪y, Q₋⁻¹ y⟫ ≤ (1 - s²B²)^{-m} ⟪y, Q₊ y⟫`. This is
the form taken by `I ⊗ ⨂ⱼ (I ± s Aⱼ)` in a product eigenbasis of the commuting `Aⱼ`. -/
theorem diagonal_inverse_domination {α : Type*} [Fintype α] {m : ℕ} (t : α → Fin m → ℝ)
    {s B : ℝ} (hs : 0 ≤ s) (ht : ∀ i j, |t i j| ≤ B) (hsB : s * B < 1) (y : α → ℝ) :
    ∑ i, (∏ j, (1 - s * t i j))⁻¹ * y i ^ 2 ≤
      ((1 - s ^ 2 * B ^ 2)⁻¹) ^ m * ∑ i, (∏ j, (1 + s * t i j)) * y i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (prod_inv_one_sub_le (t i) hs (ht i) hsB) (sq_nonneg _)

/-! ### Exponent bookkeeping (l.388, l.416, l.426–428) -/

/-- With `κ ε e ≤ η/2` and `0 ≤ s ≤ 1`, the expansion factor is at most `e^{-sηm/2}`. -/
theorem expansion_factor_le {s η κ ε : ℝ} (m : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hκ : 0 ≤ κ)
    (hε : 0 ≤ ε) (hsmall : κ * ε * exp 1 ≤ η / 2) :
    exp (-(s * η * m)) * (1 + κ * s * ε * exp s) ^ m ≤ exp (-(s * η * m / 2)) := by
  have hes : exp s ≤ exp 1 := Real.exp_le_exp.mpr hs1
  have h1 : κ * s * ε * exp s ≤ s * η / 2 := by
    have : κ * s * ε * exp s ≤ s * (κ * ε * exp 1) := by
      have := mul_le_mul_of_nonneg_left hes (mul_nonneg (mul_nonneg hκ hs0) hε)
      nlinarith [this]
    nlinarith [this, mul_le_mul_of_nonneg_left hsmall hs0]
  have h2 : 1 + κ * s * ε * exp s ≤ exp (s * η / 2) := by
    calc 1 + κ * s * ε * exp s ≤ exp (κ * s * ε * exp s) := by
          linarith [Real.add_one_le_exp (κ * s * ε * exp s)]
      _ ≤ exp (s * η / 2) := Real.exp_le_exp.mpr h1
  have h3 : (1 + κ * s * ε * exp s) ^ m ≤ exp (m * (s * η / 2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) h2 m
  calc exp (-(s * η * m)) * (1 + κ * s * ε * exp s) ^ m
      ≤ exp (-(s * η * m)) * exp (m * (s * η / 2)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = exp (-(s * η * m / 2)) := by rw [← Real.exp_add]; ring_nf

/-- `(1 - x)⁻¹ ≤ 1 + (4/3) x` for `0 ≤ x ≤ 1/4`. -/
theorem inv_one_sub_le_one_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 4) :
    (1 - x)⁻¹ ≤ 1 + 4 / 3 * x := by
  have hpos : 0 < 1 - x := by linarith
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith

/-- **Choice of the tilt parameter** (l.426–428): for `0 < η ≤ 1` and `B ≥ 1` there is
`s ∈ (0,1]` with `sB ≤ 1/2` and `(1 - s²B²)^{-1} ≤ e^{sη/2}`, i.e.
`-log(1 - s²B²) ≤ sη/2`. Explicitly `s = min (1/(2B)) (3η/(8B²))`. -/
theorem exists_tilt_parameter {η B : ℝ} (hη : 0 < η) (hB : 1 ≤ B) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * B ≤ 1 / 2 ∧ (1 - s ^ 2 * B ^ 2)⁻¹ ≤ exp (s * η / 2) := by
  have hB0 : 0 < B := by linarith
  set s := min (1 / (2 * B)) (3 * η / (8 * B ^ 2)) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hsa : s ≤ 1 / (2 * B) := min_le_left _ _
  have hsb : s ≤ 3 * η / (8 * B ^ 2) := min_le_right _ _
  have hsB : s * B ≤ 1 / 2 := by
    calc s * B ≤ 1 / (2 * B) * B := mul_le_mul_of_nonneg_right hsa hB0.le
      _ = 1 / 2 := by field_simp
  have hs1 : s ≤ 1 := by
    have : 1 / (2 * B) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  refine ⟨s, hs0, hs1, hsB, ?_⟩
  have hx0 : 0 ≤ s ^ 2 * B ^ 2 := by positivity
  have hx1 : s ^ 2 * B ^ 2 ≤ 1 / 4 := by
    have : s ^ 2 * B ^ 2 = (s * B) ^ 2 := by ring
    rw [this]; nlinarith [mul_pos hs0 hB0]
  have hlin : 4 / 3 * (s ^ 2 * B ^ 2) ≤ s * η / 2 := by
    have h8 : s * (8 * B ^ 2) ≤ 3 * η := by
      rw [le_div_iff₀ (by positivity)] at hsb; linarith
    nlinarith [hs0, h8]
  calc (1 - s ^ 2 * B ^ 2)⁻¹ ≤ 1 + 4 / 3 * (s ^ 2 * B ^ 2) := inv_one_sub_le_one_add hx0 hx1
    _ ≤ exp (4 / 3 * (s ^ 2 * B ^ 2)) := by linarith [Real.add_one_le_exp (4 / 3 * (s ^ 2 * B ^ 2))]
    _ ≤ exp (s * η / 2) := Real.exp_le_exp.mpr hlin

/-! ### Assembly: Theorem 2.1 on a finite sample space -/

/-- Real bilinear form of a kernel. -/
def bf (M : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ := ∑ u, ∑ v, x u * M u v * y v

theorem bf_self (M : Matrix ι ι ℝ) (x : ι → ℝ) : bf M x x = qf M x := rfl

/-- `|⟨F, K G⟩| ≤ ⟨|F|, K |G|⟩` for a pointwise nonnegative kernel (l.377). -/
theorem abs_bf_le (M : Matrix ι ι ℝ) (hM : ∀ u v, 0 ≤ M u v) (x y : ι → ℝ) :
    |bf M x y| ≤ bf M (fun u => |x u|) (fun v => |y v|) := by
  unfold bf
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hM u v)]

section Assembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_sum_smul_sum_smul (Φ : ι → E) (L : E →ₗ[ℝ] E) (x y : ι → ℝ) :
    ⟪∑ u, x u • Φ u, L (∑ v, y v • Φ v)⟫_ℝ = ∑ u, ∑ v, x u * ⟪Φ u, L (Φ v)⟫_ℝ * y v := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- **NeutralMode Theorem 2.1 (finite-sample form).** Let `Rz` be the Hilbert-space realisation
of §2.2 for coordinate functions `f_j` with `|f_j| ≤ 1`, empirical mean `≥ η` on `A` and
`≤ -η` on `B`. Assume the numerical relations of l.388 and l.426–427: `κ ε e ≤ η/2`,
`0 ≤ s ≤ 1`, `0 ≤ s B₀ < 1` and `(1 - s²B₀²)^{-1} ≤ e^{sη/2}`. Then for `F, G ≥ 0` supported on
`A, B`,
`|⟨F, K G⟩| ≤ e^{-sηm/4} ⟨F,KF⟩^{1/2} ⟨G,KG⟩^{1/2}`.
The exponent `a = sη/4` depends only on `η` and `B₀ = B₀(D,L,ε)` (see
`exists_tilt_parameter`). -/
theorem tensor_exponential_separation {m : ℕ} {f : Fin m → ι → ℝ} {κ ε s B₀ η : ℝ}
    (Rz : GaussianTiltRealization E ι m f κ ε s B₀) (A B : Finset ι) (F G : ι → ℝ)
    (hf : ∀ j u, |f j u| ≤ 1)
    (hsepA : ∀ u ∈ A, η * m ≤ ∑ j, f j u) (hsepB : ∀ v ∈ B, ∑ j, f j v ≤ -(η * m))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hsmall : κ * ε * exp 1 ≤ η / 2)
    (hB0 : 0 ≤ B₀) (hsB : s * B₀ < 1) (hpar : (1 - s ^ 2 * B₀ ^ 2)⁻¹ ≤ exp (s * η / 2))
    (hF : ∀ u, 0 ≤ F u) (hFA : ∀ u, u ∉ A → F u = 0)
    (hG : ∀ u, 0 ≤ G u) (hGB : ∀ u, u ∉ B → G u = 0) :
    |bf (superKernel Rz.H Rz.k) F G| ≤
      exp (-(s * η * m / 4)) *
        (√(qf (superKernel Rz.H Rz.k) F) * √(qf (superKernel Rz.H Rz.k) G)) := by
  set K := superKernel Rz.H Rz.k with hK
  set ΦF : E := ∑ u, F u • Rz.Φ u
  set ΦG : E := ∑ u, G u • Rz.Φ u
  -- Gram identities
  have hgramLin : ∀ x y : ι → ℝ,
      ⟪∑ u, x u • Rz.Φ u, (LinearMap.id : E →ₗ[ℝ] E) (∑ v, y v • Rz.Φ v)⟫_ℝ = bf K x y := by
    intro x y
    rw [inner_sum_smul_sum_smul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [hK, superKernel, Rz.gram]
  have hFG : ⟪ΦF, ΦG⟫_ℝ = bf K F G := by simpa using hgramLin F G
  have hnormF : ‖ΦF‖ ^ 2 = qf K F := by
    rw [← real_inner_self_eq_norm_sq]; simpa using hgramLin F F
  have hnormG : ‖ΦG‖ ^ 2 = qf K G := by
    rw [← real_inner_self_eq_norm_sq]; simpa using hgramLin G G
  have hminus : ⟪ΦF, Rz.Qm ΦF⟫_ℝ = qf (tiltedKernel Rz.H Rz.k Rz.a s) F := by
    rw [inner_sum_smul_sum_smul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [tiltedKernel, Rz.gram_minus]
  have hplus : ⟪ΦG, Rz.Qp ΦG⟫_ℝ = qf (tiltedKernel Rz.H Rz.k (fun j => -Rz.a j) s) G := by
    rw [inner_sum_smul_sum_smul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hp : ∏ j, (Rz.k j u v + s * Rz.a j u v) = ∏ j, (Rz.k j u v - s * -(Rz.a j u v)) :=
      Finset.prod_congr rfl fun j _ => by ring
    simp only [tiltedKernel, Rz.gram_plus, Matrix.of_apply, Matrix.neg_apply, hp]
  -- the two tilted bounds (2.4)
  have hρ := expansion_factor_le (κ := κ) (ε := ε) m hs0 hs1 hκ hε hsmall
  have hTF : ⟪ΦF, Rz.Qm ΦF⟫_ℝ ≤ exp (-(s * η * m / 2)) * ‖ΦF‖ ^ 2 := by
    rw [hminus, hnormF]
    have := tilt_kernel_bound Rz.H Rz.k Rz.kst Rz.a f A F Rz.H_posSemidef Rz.H_nonneg
      Rz.k_posSemidef Rz.k_nonneg Rz.kst_posSemidef Rz.kst_nonneg Rz.kst_wide Rz.approx hf
      hs0 hs1 hε hsepA hF hFA
    exact this.trans (mul_le_mul_of_nonneg_right hρ (qf_nonneg (by
      simpa [hK] using (show (superKernel Rz.H Rz.k).PosSemidef from by
        have h := posSemidef_hadamard Rz.H_posSemidef
          (hprod_posSemidef Finset.univ Rz.k fun j _ => Rz.k_posSemidef j)
        convert h using 1)) F))
  have hTG : ⟪ΦG, Rz.Qp ΦG⟫_ℝ ≤ exp (-(s * η * m / 2)) * ‖ΦG‖ ^ 2 := by
    rw [hplus, hnormG]
    have happ' : ∀ j u v, |(fun j => -Rz.a j) j u v - ((fun j u => -f j u) j u +
        (fun j u => -f j u) j v) / 2 * Rz.k j u v| ≤ ε * Rz.kst j u v := by
      intro j u v
      have := Rz.approx j u v
      rw [← abs_neg]; convert this using 2; simp only [Matrix.neg_apply]; ring
    have hf' : ∀ j u, |(fun j u => -f j u) j u| ≤ 1 := fun j u => by
      simpa only [abs_neg] using hf j u
    have hsep' : ∀ v ∈ B, η * m ≤ ∑ j, (fun j u => -f j u) j v := fun v hv => by
      simp only [Finset.sum_neg_distrib]; linarith [hsepB v hv]
    have := tilt_kernel_bound Rz.H Rz.k Rz.kst (fun j => -Rz.a j) (fun j u => -f j u) B G
      Rz.H_posSemidef Rz.H_nonneg Rz.k_posSemidef Rz.k_nonneg Rz.kst_posSemidef Rz.kst_nonneg
      Rz.kst_wide happ' hf' hs0 hs1 hε hsep' hG hGB
    exact this.trans (mul_le_mul_of_nonneg_right hρ (qf_nonneg (by
      have h := posSemidef_hadamard Rz.H_posSemidef
        (hprod_posSemidef Finset.univ Rz.k fun j _ => Rz.k_posSemidef j)
      convert h using 1) G))
  -- abstract tilt
  have hc0 : 0 ≤ ((1 - s ^ 2 * B₀ ^ 2)⁻¹) ^ m := by
    have : 0 < 1 - s ^ 2 * B₀ ^ 2 := by nlinarith [mul_nonneg hs0 hB0]
    positivity
  have hsq := abstract_tilt Rz.Qm Rz.Qp Rz.Rinv Rz.Qm_symm Rz.Qm_nonneg Rz.Qm_rightInv
    Rz.inverse_domination hc0 hTF hTG
  -- numerical constant: ρ² c ≤ e^{-sηm/2} = (e^{-sηm/4})²
  have hcbound : ((1 - s ^ 2 * B₀ ^ 2)⁻¹) ^ m ≤ exp (m * (s * η / 2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (by nlinarith [mul_nonneg hs0 hB0])) hpar m
  have hconst : exp (-(s * η * m / 2)) ^ 2 * ((1 - s ^ 2 * B₀ ^ 2)⁻¹) ^ m ≤
      exp (-(s * η * m / 4)) ^ 2 := by
    calc exp (-(s * η * m / 2)) ^ 2 * ((1 - s ^ 2 * B₀ ^ 2)⁻¹) ^ m
        ≤ exp (-(s * η * m / 2)) ^ 2 * exp (m * (s * η / 2)) :=
          mul_le_mul_of_nonneg_left hcbound (by positivity)
      _ = exp (-(s * η * m / 4)) ^ 2 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hfinal : ⟪ΦF, ΦG⟫_ℝ ^ 2 ≤ (exp (-(s * η * m / 4)) * (‖ΦF‖ * ‖ΦG‖)) ^ 2 := by
    calc ⟪ΦF, ΦG⟫_ℝ ^ 2 ≤ exp (-(s * η * m / 2)) ^ 2 * ((1 - s ^ 2 * B₀ ^ 2)⁻¹) ^ m *
          (‖ΦF‖ ^ 2 * ‖ΦG‖ ^ 2) := hsq
      _ ≤ exp (-(s * η * m / 4)) ^ 2 * (‖ΦF‖ ^ 2 * ‖ΦG‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (exp (-(s * η * m / 4)) * (‖ΦF‖ * ‖ΦG‖)) ^ 2 := by ring
  have habs : |⟪ΦF, ΦG⟫_ℝ| ≤ exp (-(s * η * m / 4)) * (‖ΦF‖ * ‖ΦG‖) := by
    have h := Real.abs_le_sqrt hfinal
    rwa [Real.sqrt_sq (by positivity)] at h
  have hsF : √(qf K F) = ‖ΦF‖ := by rw [← hnormF, Real.sqrt_sq (norm_nonneg _)]
  have hsG : √(qf K G) = ‖ΦG‖ := by rw [← hnormG, Real.sqrt_sq (norm_nonneg _)]
  rw [hsF, hsG, ← hFG]
  exact habs

/-- **Signed form** (l.377): for arbitrary real `F, G` supported on `A, B`, compare with
`|F|, |G|`, which are supported on the same sets. -/
theorem tensor_exponential_separation_abs {m : ℕ} {f : Fin m → ι → ℝ} {κ ε s B₀ η : ℝ}
    (Rz : GaussianTiltRealization E ι m f κ ε s B₀) (A B : Finset ι) (F G : ι → ℝ)
    (hf : ∀ j u, |f j u| ≤ 1)
    (hsepA : ∀ u ∈ A, η * m ≤ ∑ j, f j u) (hsepB : ∀ v ∈ B, ∑ j, f j v ≤ -(η * m))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hsmall : κ * ε * exp 1 ≤ η / 2)
    (hB0 : 0 ≤ B₀) (hsB : s * B₀ < 1) (hpar : (1 - s ^ 2 * B₀ ^ 2)⁻¹ ≤ exp (s * η / 2))
    (hFA : ∀ u, u ∉ A → F u = 0) (hGB : ∀ u, u ∉ B → G u = 0) :
    |bf (superKernel Rz.H Rz.k) F G| ≤
      exp (-(s * η * m / 4)) * (√(qf (superKernel Rz.H Rz.k) (fun u => |F u|)) *
        √(qf (superKernel Rz.H Rz.k) (fun u => |G u|))) := by
  have hKnn : ∀ u v, 0 ≤ superKernel Rz.H Rz.k u v := fun u v => by
    simp only [superKernel, Matrix.of_apply]
    exact mul_nonneg (Rz.H_nonneg u v) (Finset.prod_nonneg fun j _ => Rz.k_nonneg j u v)
  refine (abs_bf_le _ hKnn F G).trans ?_
  have h := tensor_exponential_separation Rz A B (fun u => |F u|) (fun u => |G u|) hf hsepA
    hsepB hs0 hs1 hκ hε hsmall hB0 hsB hpar (fun u => abs_nonneg _)
    (fun u hu => by simp [hFA u hu]) (fun u => abs_nonneg _) (fun u hu => by simp [hGB u hu])
  exact (le_abs_self _).trans h

end Assembly

/-! ### The variational transfer-gap upper bound (§7, l.1070–1092) -/

section TransferGap

/-- For `{0,1}`-valued reals, `xy = (x + y - |x - y|)/2`. -/
theorem indicator_mul_identity {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    x * y = (x + y - |x - y|) / 2 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- **Covariance of two indicators.** For `{0,1}`-valued integrable `F, G` on a probability
space with equal means `p`, `Cov(F, G) = p(1-p) - ½ E|F - G|`; here `E|F-G| = P(F ≠ G)`.
This gives l.1071–1073: `Cov(F₀, F_{2a}) ≥ v - ½ P(F₀ ≠ F_{2a})`, with equality. -/
theorem indicator_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F G : Ω → ℝ) (hF : ∀ ω, F ω = 0 ∨ F ω = 1)
    (hG : ∀ ω, G ω = 0 ∨ G ω = 1) (hFi : Integrable F μ) (hGi : Integrable G μ)
    (hmean : ∫ ω, F ω ∂μ = ∫ ω, G ω ∂μ) :
    (∫ ω, F ω * G ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ ω, G ω ∂μ) =
      ((∫ ω, F ω ∂μ) - (∫ ω, F ω ∂μ) ^ 2) - (∫ ω, |F ω - G ω| ∂μ) / 2 := by
  have h : (fun ω => F ω * G ω) = fun ω => (F ω + G ω - |F ω - G ω|) / 2 :=
    funext fun ω => indicator_mul_identity (hF ω) (hG ω)
  have h1 : Integrable (fun ω => F ω + G ω) μ := hFi.add hGi
  have h2 : Integrable (fun ω => |F ω - G ω|) μ := (hFi.sub hGi).abs
  have hsub := integral_sub h1 h2
  have hadd := integral_add hFi hGi
  rw [h, integral_div, hsub, hadd, ← hmean]
  ring

/-- Variance of an indicator with mean in `[1/3, 2/3]` is at least `2/9` (l.1070). -/
theorem variance_lower {p : ℝ} (h1 : 1 / 3 ≤ p) (h2 : p ≤ 2 / 3) : 2 / 9 ≤ p - p ^ 2 := by
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Powers of an operator contracting by `r` on an invariant subspace `W`. -/
theorem pow_apply_mem_norm_le (T : E →ₗ[ℝ] E) (W : Submodule ℝ E) (hW : ∀ x ∈ W, T x ∈ W)
    {r : ℝ} (hr : 0 ≤ r) (hT : ∀ x ∈ W, ‖T x‖ ≤ r * ‖x‖) (n : ℕ) :
    ∀ x ∈ W, (T ^ n) x ∈ W ∧ ‖(T ^ n) x‖ ≤ r ^ n * ‖x‖ := by
  induction n with
  | zero => intro x hx; simp [hx]
  | succ n ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih x hx
    rw [pow_succ', Module.End.mul_apply]
    refine ⟨hW _ h1, ?_⟩
    calc ‖T ((T ^ n) x)‖ ≤ r * ‖(T ^ n) x‖ := hT _ h1
      _ ≤ r * (r ^ n * ‖x‖) := mul_le_mul_of_nonneg_left h2 hr
      _ = r ^ (n + 1) * ‖x‖ := by ring

/-- From `v - ε/2 ≤ v e^{-nE}` with `0 ≤ ε ≤ v`, deduce `E ≤ ε/(v n)` (l.1088). -/
theorem gap_le_of_covariance {v ε Egap : ℝ} {n : ℕ} (hn : 0 < n) (hv : 0 < v) (hε : 0 ≤ ε)
    (hεv : ε ≤ v) (h : v - ε / 2 ≤ v * exp (-(n * Egap))) : Egap ≤ ε / (v * n) := by
  set x := ε / (2 * v) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ (by positivity)]; linarith
  have hvx : v * (1 - x) = v - ε / 2 := by rw [hx]; field_simp
  have h1 : 1 - x ≤ exp (-(n * Egap)) := by
    have : v * (1 - x) ≤ v * exp (-(n * Egap)) := by rw [hvx]; exact h
    exact le_of_mul_le_mul_left this hv
  have hpos : 0 < 1 - x := by linarith
  have h2 : log (1 - x) ≤ -(n * Egap) := by
    rw [← Real.exp_le_exp, Real.exp_log hpos]; exact h1
  have h3 : -(2 * x) ≤ log (1 - x) := by
    have hl := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
    linarith
  have hnE : (n : ℝ) * Egap ≤ ε / v := by
    have : 2 * x = ε / v := by rw [hx]; field_simp
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hv] at hnE
  nlinarith [hnE]

/-- **Variational transfer-gap upper bound** (NeutralMode §7). Let `T` leave a subspace `W`
invariant and contract it by `e^{-E}`. In the paper `W` is the part of the scalar sector
orthogonal to `Ω`, so `E = E_sc`. Let `ψ₂ ∈ W`, `‖ψᵢ‖² ≤ v`, and suppose the `n`-step
correlation is at least `v - ε/2`. Then `E ≤ ε / (v n)`. With `n = a+1`,
`ε = e^{-ca³}` and `v ≥ 2/9` this is `E_sc ≤ C a^{-1} e^{-ca³}` (l.1088). -/
theorem transfer_gap_upper_bound (T : E →ₗ[ℝ] E) (W : Submodule ℝ E) (hW : ∀ x ∈ W, T x ∈ W)
    {Egap : ℝ} (hT : ∀ x ∈ W, ‖T x‖ ≤ exp (-Egap) * ‖x‖) {ψ₁ ψ₂ : E} (h₂ : ψ₂ ∈ W)
    {v ε : ℝ} {n : ℕ} (hn : 0 < n) (hv : 0 < v) (hε : 0 ≤ ε) (hεv : ε ≤ v)
    (hψ₁ : ‖ψ₁‖ ^ 2 ≤ v) (hψ₂ : ‖ψ₂‖ ^ 2 ≤ v) (hcov : v - ε / 2 ≤ ⟪ψ₁, (T ^ n) ψ₂⟫_ℝ) :
    Egap ≤ ε / (v * n) := by
  refine gap_le_of_covariance hn hv hε hεv (hcov.trans ?_)
  obtain ⟨-, hnorm⟩ := pow_apply_mem_norm_le T W hW (Real.exp_pos _).le hT n ψ₂ h₂
  have hprod : ‖ψ₁‖ * ‖ψ₂‖ ≤ v := by
    nlinarith [sq_nonneg (‖ψ₁‖ - ‖ψ₂‖)]
  calc ⟪ψ₁, (T ^ n) ψ₂⟫_ℝ ≤ ‖ψ₁‖ * ‖(T ^ n) ψ₂‖ := real_inner_le_norm _ _
    _ ≤ ‖ψ₁‖ * (exp (-Egap) ^ n * ‖ψ₂‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = exp (-(n * Egap)) * (‖ψ₁‖ * ‖ψ₂‖) := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ exp (-(n * Egap)) * v := mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = v * exp (-(n * Egap)) := by ring

/-- Numerical check of l.1048: `(1 - 24δ)(1 - δ) > 1/2` at `δ = 10⁻³`, and `1 - 54δ > 0`. -/
theorem window_fraction_check :
    (1 - 24 * (1 / 1000 : ℝ)) * (1 - 1 / 1000) > 1 / 2 ∧ (0 : ℝ) < 1 - 54 * (1 / 1000) := by
  constructor <;> norm_num

end TransferGap

/-! ### Elementary plaquette estimates (§3, l.461–468, l.711) -/

section Elementary

/-- `cos θ ≤ exp(-θ²/2)` on `[0, π/2]` (l.461). Proof: `θ ↦ cos θ · e^{θ²/2}` is antitone there,
since its derivative `e^{θ²/2}(θ cos θ - sin θ) ≤ 0` by `θ ≤ tan θ`. -/
theorem cos_le_exp_neg_sq_div_two {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    cos θ ≤ exp (-(θ ^ 2 / 2)) := by
  set g : ℝ → ℝ := fun x => cos x * exp (x ^ 2 / 2) with hg
  have hderiv : ∀ x, HasDerivAt g (exp (x ^ 2 / 2) * (x * cos x - sin x)) x := by
    intro x
    have h2 : HasDerivAt (fun x => exp (x ^ 2 / 2)) (exp (x ^ 2 / 2) * x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).exp
      convert this using 1; push_cast; ring
    convert (Real.hasDerivAt_cos x).mul h2 using 1
    ring
  have hanti : AntitoneOn g (Set.Icc 0 (π / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
    · exact (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have hcos : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      have htan : x ≤ tan x := Real.le_tan hx.1.le hx.2
      have hxs : x * cos x ≤ sin x := by
        rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan; exact htan
      have := Real.exp_pos (x ^ 2 / 2)
      nlinarith
  have hmain := hanti ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨h0, h1⟩ h0
  simp only [hg, Real.cos_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, Real.exp_zero] at hmain
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact hmain

/-- `u_p = cos^{2p+1} θ ≤ e^{-pθ²}` on `[0, π]` (l.461–462). -/
theorem odd_pow_cos_le_exp {θ : ℝ} (p : ℕ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    cos θ ^ (2 * p + 1) ≤ exp (-(p * θ ^ 2)) := by
  by_cases hθ : θ ≤ π / 2
  · have hc0 : 0 ≤ cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ⟩
    calc cos θ ^ (2 * p + 1) ≤ exp (-(θ ^ 2 / 2)) ^ (2 * p + 1) :=
          pow_le_pow_left₀ hc0 (cos_le_exp_neg_sq_div_two h0 hθ) _
      _ = exp ((2 * p + 1 : ℕ) * (-(θ ^ 2 / 2))) := by rw [Real.exp_nat_mul]
      _ ≤ exp (-(p * θ ^ 2)) := by
          apply Real.exp_le_exp.mpr; push_cast; nlinarith [sq_nonneg θ]
  · have hc : cos θ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    have hodd : Odd (2 * p + 1) := odd_two_mul_add_one p
    exact (hodd.pow_nonpos hc).trans (Real.exp_pos _).le

/-- `1 - wⁿ ≤ n (1 - w)` for `|w| ≤ 1` (used for `1 - u_p ≤ (2p+1)(1-w)`, l.468). -/
theorem one_sub_pow_le {w : ℝ} (n : ℕ) (hw : |w| ≤ 1) : 1 - w ^ n ≤ n * (1 - w) := by
  have hgeom : (∑ i ∈ Finset.range n, w ^ i) * (w - 1) = w ^ n - 1 := geom_sum_mul w n
  have hsum : ∑ i ∈ Finset.range n, w ^ i ≤ n := by
    calc ∑ i ∈ Finset.range n, w ^ i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            calc w ^ i ≤ |w ^ i| := le_abs_self _
              _ = |w| ^ i := abs_pow w i
              _ ≤ 1 := pow_le_one₀ (abs_nonneg w) hw
      _ = n := by simp
  have hw1 : 0 ≤ 1 - w := by have := (abs_le.mp hw).2; linarith
  nlinarith [hgeom, mul_le_mul_of_nonneg_right hsum hw1]

/-- Bernoulli lower bound (l.711): if `1 - θ²/2 ≤ w` and `θ² ≤ 2`, then
`wⁿ ≥ 1 - n θ²/2`. -/
theorem one_sub_le_pow {θ w : ℝ} (n : ℕ) (hw : 1 - θ ^ 2 / 2 ≤ w) (hθ : θ ^ 2 ≤ 2) :
    1 - n * (θ ^ 2 / 2) ≤ w ^ n := by
  have h0 : 0 ≤ 1 - θ ^ 2 / 2 := by linarith
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(θ ^ 2 / 2) by nlinarith [sq_nonneg θ]) n
  calc 1 - n * (θ ^ 2 / 2) = 1 + n * (-(θ ^ 2 / 2)) := by ring
    _ ≤ (1 + -(θ ^ 2 / 2)) ^ n := hb
    _ = (1 - θ ^ 2 / 2) ^ n := by ring
    _ ≤ w ^ n := pow_le_pow_left₀ h0 hw n

end Elementary

end GaussianSuperposition
end YangMillsLattice
