import Mathlib

/-!
# Slice Coulomb-gauge and potential comparison inequalities (`CoulombCubes.tex`)

This file machine-checks the finite, deterministic steps that the gauge and potential
theorems of `CoulombCubes.tex` rest on. It also includes three algebraic steps from
`GaussianBridge.tex` that reuse the same quaternion calculus. Quaternions are `ℍ[ℝ]`:
`Re` is `.re`, `|·|²` is `Quaternion.normSq`, and real numbers enter through the
coercion `ℝ → ℍ[ℝ]`.

* `edge_excess`, `re_star_mul_skew`: the exact excess identity (e:qa) (l.299–305) and
  skewness of the current term.
* `transition_identity`: (e:transition) (l.1799–1803).
* `unit_cutoff_identity`: `|d(ζu)|² = ζ_xζ_y|du|² + |dζ|²` for unit `u` (l.1857).
* `excess_sum_identity`, `stability`: Lemma 4.2 (`l:stab`, l.1587–1608) on an arbitrary
  finite oriented graph. If both regular frames satisfy ¼-coercivity, then
  `‖du‖₂² ≤ 4‖V − W‖₂²`, which is the slice Coulomb-gauge comparison inequality.
* `face_recursion`, `one_sub_re_eq_normSq`: the face recursion of §8 (l.2989–2999).
* `one_sub_normSq_le`, `two_one_sub_re_avg`, `one_sub_sum_le_prod`: the word bounds of §9
  (l.3296–3302).
* `smallball_sum`: `Σ_j B(F_j, F_j) ≥ B(ΣF_j, ΣF_j)/J` for a positive symmetric bilinear
  form (e:smallball, l.849–854).
* `concave_ratio_antitone`, `concave_secant`, `slope_le_secant`: the potential
  comparison behind `σ_β` (l.3958–3991).
* `three_copy_bound`, `re_mul_self`, `inner_diff_avg`: `GaussianBridge.tex` l.405–410
  and l.728–733.
-/

open Finset Filter Topology
open scoped Quaternion InnerProductSpace

namespace YangMillsLattice.CoulombEstimates

/-! ## Quaternion identities -/

section QuaternionIdentities

/-- The real part is cyclic. -/
theorem re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

/-- **Edge excess identity** (`CoulombCubes.tex` (e:qa), l.299–305). Let `A = a + j`
with `a` real and `j` imaginary, and let `p, q` be unit quaternions. The change of
`Re A` under the gauge move `A ↦ p^* A q` is
`(a/2)|q − p|² − Re(p^* j q)`. -/
theorem edge_excess (a : ℝ) {j p q : ℍ[ℝ]} (hj : j.re = 0)
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) :
    ((a : ℍ[ℝ]) + j).re - (star p * ((a : ℍ[ℝ]) + j) * q).re =
      a / 2 * Quaternion.normSq (q - p) - (star p * j * q).re := by
  rw [Quaternion.normSq_def'] at hp hq ⊢
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, hj]
  linear_combination (-a / 2) * hp + (-a / 2) * hq

/-- The current term is skew: `Re(p^* j q) = −Re(q^* j p)` for imaginary `j`. -/
theorem re_star_mul_skew {j : ℍ[ℝ]} (hj : j.re = 0) (p q : ℍ[ℝ]) :
    (star p * j * q).re = -(star q * j * p).re := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hj]
  ring

/-- Ring-level form of the transition identity; `b` must commute with `x` and `y`. -/
theorem transition_identity_ring {R : Type*} [Ring R] {a b j k x y : R}
    (hbx : x * b = b * x) (hby : y * b = b * y)
    (h1 : (a + j) * y = x * (b + k)) (h2 : (a - j) * x = y * (b - k)) :
    (a + b) * (y - x) = (x + y) * k - j * (x + y) := by
  have e : (a + b) * (y - x) - ((x + y) * k - j * (x + y)) =
      ((a + j) * y - x * (b + k)) - ((a - j) * x - y * (b - k)) := by
    have : ((a + j) * y - x * (b + k)) - ((a - j) * x - y * (b - k)) =
        a * y + j * y - x * b - x * k - a * x + j * x + y * b - y * k := by noncomm_ring
    rw [this, hbx, hby]; noncomm_ring
  simp only [h1, h2, sub_self] at e
  exact sub_eq_zero.mp e

/-- **Transition identity** (`CoulombCubes.tex` (e:transition), l.1799–1803). Suppose
`A = a + j` and `B = b + k` with `j, k` imaginary, `A u_y = u_x B` and
`A^* u_x = u_y B^*`. Then `(a + b)(u_y − u_x) = (u_x + u_y)k − j(u_x + u_y)`. -/
theorem transition_identity {a b : ℝ} {j k ux uy : ℍ[ℝ]} (hj : j.re = 0) (hk : k.re = 0)
    (hA : ((a : ℍ[ℝ]) + j) * uy = ux * ((b : ℍ[ℝ]) + k))
    (hA' : star ((a : ℍ[ℝ]) + j) * ux = uy * star ((b : ℍ[ℝ]) + k)) :
    ((a + b : ℝ) : ℍ[ℝ]) * (uy - ux) = (ux + uy) * k - j * (ux + uy) := by
  rw [star_add, star_add, Quaternion.star_coe, Quaternion.star_coe,
    Quaternion.star_eq_neg.mpr hj, Quaternion.star_eq_neg.mpr hk,
    ← sub_eq_add_neg, ← sub_eq_add_neg] at hA'
  rw [Quaternion.coe_add]
  exact transition_identity_ring (Quaternion.coe_commutes b ux).symm
    (Quaternion.coe_commutes b uy).symm hA hA'

/-- **Face recursion** (`CoulombCubes.tex` l.2989–2999). Let `P = U P_i V^*` and
`B = V^* U`. Then `Re P − Re P_i = (Re B − 1) Re P_i − Im B · Im P_i`. -/
theorem face_recursion (U Pi V : ℍ[ℝ]) :
    (U * Pi * star V).re - Pi.re =
      ((star V * U).re - 1) * Pi.re -
        ((star V * U).imI * Pi.imI + (star V * U).imJ * Pi.imJ +
          (star V * U).imK * Pi.imK) := by
  have hcyc : (U * Pi * star V).re = (star V * U * Pi).re := by
    rw [re_mul_comm (U * Pi) (star V), mul_assoc]
  rw [hcyc, Quaternion.re_mul (star V * U) Pi]
  ring

/-- For a unit quaternion, `1 − Re B = |B − 1|²/2`. -/
theorem one_sub_re_eq_normSq {B : ℍ[ℝ]} (hB : Quaternion.normSq B = 1) :
    1 - B.re = Quaternion.normSq (B - 1) / 2 := by
  rw [Quaternion.normSq_def'] at hB ⊢
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  linear_combination (-1 / 2 : ℝ) * hB

/-- **Word bound** (`CoulombCubes.tex` l.3296): `1 − |R|² ≤ 2(1 − Re R)`. -/
theorem one_sub_normSq_le (R : ℍ[ℝ]) : 1 - Quaternion.normSq R ≤ 2 * (1 - R.re) := by
  rw [Quaternion.normSq_def']
  nlinarith [sq_nonneg (1 - R.re)]

/-- `Re` commutes with finite sums. -/
theorem re_finset_sum {ι : Type*} (s : Finset ι) (P : ι → ℍ[ℝ]) :
    (∑ i ∈ s, P i).re = ∑ i ∈ s, (P i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.re_add, ih]

/-- **Average of unit quaternions** (l.3296–3298): if `R` is the average of unit
quaternions `P_i`, then `2(1 − Re R) = av |1 − P_i|²`. -/
theorem two_one_sub_re_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (P : ι → ℍ[ℝ])
    (hP : ∀ i ∈ s, Quaternion.normSq (P i) = 1) :
    2 * (1 - (((s.card : ℝ)⁻¹) • ∑ i ∈ s, P i).re) =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, Quaternion.normSq (1 - P i) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hterm : ∀ i ∈ s, Quaternion.normSq (1 - P i) = 2 - 2 * (P i).re := by
    intro i hi
    have h := one_sub_re_eq_normSq (hP i hi)
    have hsym : Quaternion.normSq (1 - P i) = Quaternion.normSq (P i - 1) := by
      rw [← neg_sub, Quaternion.normSq_neg]
    rw [hsym]; linarith
  rw [Finset.sum_congr rfl hterm, Quaternion.re_smul, smul_eq_mul, re_finset_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- **Product bound** (l.3300–3302): for `x_i ∈ [0, 1]`,
`Π x_i ≥ 1 − Σ (1 − x_i)`. Apply it with `x_i = |R_i|²`. -/
theorem one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, (1 - x i) ≤ ∏ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hS : 0 ≤ ∑ i ∈ s, (1 - x i) :=
      Finset.sum_nonneg fun i hi => sub_nonneg.mpr (h1 i (Finset.mem_insert_of_mem hi))
    have hP := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    nlinarith [mul_le_mul_of_nonneg_left hP ha0]

/-- Multiplicativity of `|·|²` along an ordered word. -/
theorem normSq_list_prod (l : List ℍ[ℝ]) :
    Quaternion.normSq l.prod = (l.map Quaternion.normSq).prod :=
  map_list_prod Quaternion.normSq l

end QuaternionIdentities

/-! ## Unit cutoff identity (any real inner-product space) -/

/-- **Unit cutoff identity** (`CoulombCubes.tex` l.1857): for unit vectors `u_x, u_y`,
`‖ζ_x u_x − ζ_y u_y‖² = ζ_x ζ_y ‖u_x − u_y‖² + (ζ_x − ζ_y)²`. -/
theorem unit_cutoff_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ζx ζy : ℝ) {ux uy : E} (hx : ‖ux‖ = 1) (hy : ‖uy‖ = 1) :
    ‖ζx • ux - ζy • uy‖ ^ 2 = ζx * ζy * ‖ux - uy‖ ^ 2 + (ζx - ζy) ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, hx, hy, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |ζx| ^ 2 = ζx ^ 2 := sq_abs ζx
  have h2 : |ζy| ^ 2 = ζy ^ 2 := sq_abs ζy
  rw [mul_pow, mul_pow, h1, h2]
  ring

/-! ## Lemma 4.2: stability of the Coulomb frame on a finite graph -/

section Stability

variable {ι ε : Type*} [Fintype ε] (src tgt : ε → ι)

/-- The gauge functional `E_V(g) = −Σ_e Re(g_x^* V_e g_y)` on an oriented graph with
edge set `ε` (edge `e` runs from `src e` to `tgt e`). -/
noncomputable def gaugeEnergy (V : ε → ℍ[ℝ]) (g : ι → ℍ[ℝ]) : ℝ :=
  -∑ e, (star (g (src e)) * V e * g (tgt e)).re

/-- The discrete Dirichlet energy `‖du‖₂² = Σ_e |u_y − u_x|²`. -/
noncomputable def dirichlet (u : ι → ℍ[ℝ]) : ℝ := ∑ e, Quaternion.normSq (u (tgt e) - u (src e))

/-- **Excess sum identity** (proof of Lemma 4.2, l.1602–1606). Let `h = g u`. The excess
of `h` over `g` in problem `V`, plus the excess of `g` over `h` in problem `W`, equals
`Σ_e Re(g_x^*(V_e − W_e) g_y (1 − u_y u_x^*))`. -/
theorem excess_sum_identity (V W : ε → ℍ[ℝ]) (g u : ι → ℍ[ℝ]) :
    (gaugeEnergy src tgt V (fun x => g x * u x) - gaugeEnergy src tgt V g) +
        (gaugeEnergy src tgt W g - gaugeEnergy src tgt W (fun x => g x * u x)) =
      ∑ e, (star (g (src e)) * (V e - W e) * g (tgt e) *
        (1 - u (tgt e) * star (u (src e)))).re := by
  unfold gaugeEnergy
  beta_reduce
  rw [show ∀ a b c d : ℝ, -a - -b + (-c - -d) = (b - a) - (c - d) from
    fun a b c d => by ring, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  set gx := g (src e); set gy := g (tgt e); set ux := u (src e); set uy := u (tgt e)
  have hcyc : ∀ M : ℍ[ℝ], (star (gx * ux) * M * (gy * uy)).re =
      (star gx * M * gy * (uy * star ux)).re := by
    intro M
    rw [star_mul, show star ux * star gx * M * (gy * uy) = star ux * (star gx * M * gy * uy)
      by noncomm_ring, re_mul_comm]
    congr 1; noncomm_ring
  rw [hcyc (V e), hcyc (W e)]
  have hlin : star gx * (V e - W e) * gy * (1 - uy * star ux) =
      star gx * V e * gy - star gx * V e * gy * (uy * star ux) -
        (star gx * W e * gy - star gx * W e * gy * (uy * star ux)) := by noncomm_ring
  rw [hlin]
  simp only [Quaternion.re_sub]

/-- `|Re z| ≤ |z|` for quaternions. -/
theorem abs_re_le_norm (z : ℍ[ℝ]) : |z.re| ≤ ‖z‖ := by
  have h : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq ‖z‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    nlinarith [sq_nonneg z.imI, sq_nonneg z.imJ, sq_nonneg z.imK]
  exact abs_le_of_sq_le_sq' h (norm_nonneg z) |> fun h' => abs_le.mpr h'

/-- Each term of the excess sum is at most `|V_e − W_e| |u_y − u_x|`, for unit frames
and unit relative field. -/
theorem excess_term_le {gx gy ux uy M : ℍ[ℝ]} (hgx : ‖gx‖ = 1) (hgy : ‖gy‖ = 1)
    (hux : ‖ux‖ = 1) :
    (star gx * M * gy * (1 - uy * star ux)).re ≤ ‖M‖ * ‖uy - ux‖ := by
  have hfac : 1 - uy * star ux = (ux - uy) * star ux := by
    rw [sub_mul, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hux, mul_one,
      Quaternion.coe_one]
  refine (le_abs_self _).trans ((abs_re_le_norm _).trans (le_of_eq ?_))
  rw [hfac, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star, hgx, hgy, hux,
    ← norm_neg (ux - uy), neg_sub]
  ring

/-- **Lemma 4.2 (stability), finite-graph form.** Let `g` and `h = g u` be unit frames
with unit relative field `u`. Assume the excess of `h` over `g` in problem `V`, and of
`g` over `h` in problem `W`, are each at least `¼‖du‖₂²`. This is the ¼-coercivity
(e:coercive) for both regular frames, since `‖d(u^*)‖ = ‖du‖`. Then
`‖du‖₂² ≤ 4 ‖V − W‖₂²`, i.e. `‖du‖₂ ≤ 2‖V − W‖₂`. -/
theorem stability (V W : ε → ℍ[ℝ]) (g u : ι → ℍ[ℝ]) (hg : ∀ x, ‖g x‖ = 1)
    (hu : ∀ x, ‖u x‖ = 1)
    (hV : dirichlet src tgt u / 4 ≤
      gaugeEnergy src tgt V (fun x => g x * u x) - gaugeEnergy src tgt V g)
    (hW : dirichlet src tgt u / 4 ≤
      gaugeEnergy src tgt W g - gaugeEnergy src tgt W (fun x => g x * u x)) :
    dirichlet src tgt u ≤ 4 * ∑ e, ‖V e - W e‖ ^ 2 := by
  set D := dirichlet src tgt u with hD
  have hsum := excess_sum_identity src tgt V W g u
  have hle : D / 2 ≤ ∑ e, ‖V e - W e‖ * ‖u (tgt e) - u (src e)‖ := by
    have : D / 2 ≤ ∑ e, (star (g (src e)) * (V e - W e) * g (tgt e) *
        (1 - u (tgt e) * star (u (src e)))).re := by linarith
    exact this.trans (Finset.sum_le_sum fun e _ =>
      excess_term_le (hg (src e)) (hg (tgt e)) (hu (src e)))
  have hDeq : D = ∑ e, ‖u (tgt e) - u (src e)‖ ^ 2 := by
    rw [hD, dirichlet]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Quaternion.normSq_eq_norm_mul_self, sq]
  have hD0 : 0 ≤ D := by rw [hDeq]; positivity
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq univ (fun e => ‖V e - W e‖)
    (fun e => ‖u (tgt e) - u (src e)‖)
  rw [← hDeq] at hCS
  have hS0 : 0 ≤ ∑ e, ‖V e - W e‖ * ‖u (tgt e) - u (src e)‖ := by positivity
  have hsq : (D / 2) ^ 2 ≤ (∑ e, ‖V e - W e‖ ^ 2) * D :=
    (pow_le_pow_left₀ (by positivity) hle 2).trans hCS
  rcases hD0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

end Stability

/-! ## Reflection-positivity small ball -/

/-- **Small-ball algebra** (`CoulombCubes.tex` (e:smallball), l.849–854). For a
symmetric positive bilinear form `B` and `F = Σ_{j<J} F_j`,
`B(F, F) ≤ J Σ_j B(F_j, F_j)`. -/
theorem smallball_sum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (B : LinearMap.BilinForm ℝ M) (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x)
    {J : ℕ} (F : Fin J → M) :
    B (∑ j, F j) (∑ j, F j) ≤ J * ∑ j, B (F j) (F j) := by
  have hexp : ∀ i j, B (F i - F j) (F i - F j) =
      B (F i) (F i) + B (F j) (F j) - 2 * B (F i) (F j) := by
    intro i j
    simp only [map_sub, LinearMap.sub_apply]
    rw [hsymm (F j) (F i)]; ring
  have hnn : 0 ≤ ∑ i, ∑ j, B (F i - F j) (F i - F j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpos _
  simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnn
  have hbil : B (∑ j, F j) (∑ j, F j) = ∑ i, ∑ j, B (F i) (F j) := by
    simp only [map_sum, LinearMap.sum_apply]
    exact Finset.sum_comm
  rw [hbil]
  have h2 : ∑ i, ∑ j, 2 * B (F i) (F j) = 2 * ∑ i, ∑ j, B (F i) (F j) := by
    rw [Finset.mul_sum]; simp only [Finset.mul_sum]
  rw [h2, ← Finset.mul_sum] at hnn
  linarith

/-! ## Potential comparison: concavity, monotone ratio, secant bound -/

section Concave

/-- Discrete concavity: the increments `H (n+1) − H n` are non-increasing. -/
def DConcave (H : ℕ → ℝ) : Prop := Antitone fun n => H (n + 1) - H n

variable {H : ℕ → ℝ}

theorem telescope_sum (H : ℕ → ℝ) (a n : ℕ) :
    H (a + n) - H a = ∑ k ∈ range n, (H (a + k + 1) - H (a + k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, show a + (n + 1) = a + n + 1 by ring]; ring

theorem dconcave_le_mul (hH : DConcave H) (a n : ℕ) :
    H (a + n) - H a ≤ n * (H (a + 1) - H a) := by
  rw [telescope_sum H a n]
  have : ∀ k ∈ range n, H (a + k + 1) - H (a + k) ≤ H (a + 1) - H a :=
    fun k _ => hH (show a ≤ a + k by omega)
  calc _ ≤ ∑ _k ∈ range n, (H (a + 1) - H a) := Finset.sum_le_sum this
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

theorem dconcave_ge_mul (hH : DConcave H) (a n : ℕ) :
    n * (H (a + n + 1) - H (a + n)) ≤ H (a + n) - H a := by
  rw [telescope_sum H a n]
  have : ∀ k ∈ range n, H (a + n + 1) - H (a + n) ≤ H (a + k + 1) - H (a + k) :=
    fun k hk => hH (show a + k ≤ a + n by simp at hk; omega)
  calc _ = ∑ _k ∈ range n, (H (a + n + 1) - H (a + n)) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum this

/-- **Monotone ratio** (l.3972–3974): if `H` is concave and `H 0 ≥ 0`, then
`H R / R` is non-increasing on `R ≥ 1`. -/
theorem concave_ratio_antitone (hH : DConcave H) (h0 : 0 ≤ H 0) :
    Antitone fun n : ℕ => H (n + 1) / (n + 1 : ℝ) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hg := dconcave_ge_mul hH 0 (n + 1)
  simp only [zero_add] at hg
  push_cast at hg ⊢
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Secant bound** (l.3979–3982): for `R₁ < R₀ ≤ R`,
`H R ≤ H R₀ + (R − R₀)(H R₀ − H R₁)/(R₀ − R₁)`. -/
theorem concave_secant (hH : DConcave H) {R₁ R₀ R : ℕ} (h10 : R₁ < R₀) (h0 : R₀ ≤ R) :
    H R ≤ H R₀ + ((R : ℝ) - R₀) * ((H R₀ - H R₁) / ((R₀ : ℝ) - R₁)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h0
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h10
  -- forward increments are at most the increment at `R₀`
  have hfwd := dconcave_le_mul hH (R₁ + d + 1) n
  -- the increment at `R₀` is at most the average increment on `[R₁, R₀)`
  have hback := dconcave_ge_mul hH R₁ (d + 1)
  rw [show R₁ + (d + 1) = R₁ + d + 1 by ring] at hback
  have hd : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  push_cast at hfwd hback hd ⊢
  have hden : ((R₁ : ℝ) + d + 1 - R₁) = d + 1 := by ring
  rw [hden, show ((R₁ : ℝ) + d + 1 + n - (R₁ + d + 1)) = n by ring]
  have hinc : H (R₁ + d + 1 + 1) - H (R₁ + d + 1) ≤ (H (R₁ + d + 1) - H R₁) / (d + 1) := by
    rw [le_div_iff₀ hd]; linarith
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hinc hn]

/-- **Slope from concavity** (l.3984–3991): if `H R / R → σ`, then `σ` is at most the
secant slope between any `R₁ < R₀`. -/
theorem slope_le_secant (hH : DConcave H) {σ : ℝ}
    (hσ : Tendsto (fun R : ℕ => H R / R) atTop (𝓝 σ)) {R₁ R₀ : ℕ} (h10 : R₁ < R₀) :
    σ ≤ (H R₀ - H R₁) / ((R₀ : ℝ) - R₁) := by
  set s := (H R₀ - H R₁) / ((R₀ : ℝ) - R₁)
  have hbound : ∀ᶠ R : ℕ in atTop, H R / R ≤ H R₀ / R + s - s * R₀ / R := by
    refine eventually_atTop.mpr ⟨R₀ + 1, fun R hR => ?_⟩
    have hRpos : (0 : ℝ) < R := by
      have : 0 < R := by omega
      exact_mod_cast this
    have hsec := concave_secant hH h10 (show R₀ ≤ R by omega)
    rw [div_le_iff₀ hRpos]
    have : (H R₀ / R + s - s * R₀ / R) * R = H R₀ + (R - R₀) * s := by
      field_simp; ring
    rw [this]; exact hsec
  have hlim : Tendsto (fun R : ℕ => H R₀ / R + s - s * R₀ / R) atTop (𝓝 (0 + s - 0)) := by
    refine ((tendsto_const_div_atTop_nhds_zero_nat (H R₀)).add tendsto_const_nhds).sub ?_
    exact tendsto_const_div_atTop_nhds_zero_nat (s * R₀)
  rw [zero_add, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto hσ hlim hbound

/-- **Existence of the slope** (l.3972–3976): if `H` is concave and non-negative, then
`H (R+1)/(R+1)` converges. -/
theorem slope_exists (hH : DConcave H) (hpos : ∀ n, 0 ≤ H n) :
    ∃ σ, Tendsto (fun n : ℕ => H (n + 1) / (n + 1 : ℝ)) atTop (𝓝 σ) := by
  refine ⟨_, tendsto_atTop_ciInf (concave_ratio_antitone hH (hpos 0)) ⟨0, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (hpos _) (by positivity)

end Concave

/-! ## `GaussianBridge.tex` algebra -/

/-- **Three-copy bound** (`GaussianBridge.tex` l.405–410, l.761–765). Suppose
`‖h_a + h_b‖ ≤ A + ε(‖h_a‖ + ‖h_b‖)` for all distinct `a, b` among three vectors, with
`0 ≤ ε < 1/3`. Then every `‖h_i‖ ≤ 3A/(2 − 6ε)`. -/
theorem three_copy_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : Fin 3 → G) {A ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 3)
    (hpair : ∀ a b, a ≠ b → ‖h a + h b‖ ≤ A + ε * (‖h a‖ + ‖h b‖)) (i : Fin 3) :
    ‖h i‖ ≤ 3 * A / (2 - 6 * ε) := by
  -- `2 h_a = (h_a + h_b) + (h_a + h_c) − (h_b + h_c)`
  have key : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      2 * ‖h a‖ ≤ 3 * A + 2 * ε * (‖h a‖ + ‖h b‖ + ‖h c‖) := by
    intro a b c hab hac hbc
    have e : (2 : ℝ) * ‖h a‖ = ‖(h a + h b) + (h a + h c) - (h b + h c)‖ := by
      rw [show (h a + h b) + (h a + h c) - (h b + h c) = h a + h a by abel, ← two_smul ℝ,
        norm_smul]; norm_num
    rw [e]
    calc _ ≤ ‖(h a + h b) + (h a + h c)‖ + ‖h b + h c‖ := norm_sub_le _ _
      _ ≤ ‖h a + h b‖ + ‖h a + h c‖ + ‖h b + h c‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith [hpair a b hab, hpair a c hac, hpair b c hbc]
  have k0 := key 0 1 2 (by decide) (by decide) (by decide)
  have k1 := key 1 0 2 (by decide) (by decide) (by decide)
  have k2 := key 2 0 1 (by decide) (by decide) (by decide)
  have hden : 0 < 2 - 6 * ε := by linarith
  have n0 := norm_nonneg (h 0); have n1 := norm_nonneg (h 1); have n2 := norm_nonneg (h 2)
  -- the sum `S` of the three norms satisfies `S (2 − 6ε) ≤ 9A`
  have hS : (‖h 0‖ + ‖h 1‖ + ‖h 2‖) * (2 - 6 * ε) ≤ 9 * A := by nlinarith
  rw [le_div_iff₀ hden]
  have hSε := mul_le_mul_of_nonneg_left hS hε0
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · nlinarith [mul_le_mul_of_nonneg_right k0 hden.le]
  · nlinarith [mul_le_mul_of_nonneg_right k1 hden.le]
  · nlinarith [mul_le_mul_of_nonneg_right k2 hden.le]

/-- `Re(w²) = 2(Re w)² − |w|²` (`GaussianBridge.tex` l.728–733). -/
theorem re_mul_self (w : ℍ[ℝ]) : (w * w).re = 2 * w.re ^ 2 - Quaternion.normSq w := by
  rw [Quaternion.normSq_def', Quaternion.re_mul]; ring

/-- `⟪a − b, (r₁ a + r₂ b)/2⟫ = (r₁ − r₂)‖a − b‖²/4` for unit `a, b`
(`GaussianBridge.tex` l.728–733; for quaternions `⟪x, y⟫ = Re(x y^*)`). -/
theorem inner_diff_avg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (r₁ r₂ : ℝ) :
    ⟪a - b, (1 / 2 : ℝ) • (r₁ • a + r₂ • b)⟫_ℝ = (r₁ - r₂) * ‖a - b‖ ^ 2 / 4 := by
  rw [norm_sub_sq_real, ha, hb, real_inner_smul_right, inner_add_right, inner_sub_left,
    inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb,
    real_inner_comm b a]
  ring

/-- Quaternion form: `Re((a − b)((r₁a + r₂b)/2)^*) = (r₁ − r₂)|a − b|²/4`. -/
theorem re_diff_mul_star_avg {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (r₁ r₂ : ℝ) :
    ((a - b) * star ((1 / 2 : ℝ) • (r₁ • a + r₂ • b))).re =
      (r₁ - r₂) * Quaternion.normSq (a - b) / 4 := by
  rw [← Quaternion.inner_def, inner_diff_avg ha hb, Quaternion.normSq_eq_norm_mul_self, sq]

end YangMillsLattice.CoulombEstimates
