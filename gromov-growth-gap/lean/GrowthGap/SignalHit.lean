module
public import GrowthGap.SignalPrice

/-! The covariance of the mixed walk has polynomial overlap with the
active increments. There is no cardinality factor in the overlap bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Frame
open Finset Walks Real
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {u D i : ℕ} {S : Finset G} {R : Law G}
  (h : Frame u D)

include h
set_option maxHeartbeats 600000 in
theorem hit_lower (v : Ready S u D) (hi : i ≤ lastIndex u)
    (sym : R.Symm) (sub : R.dom ⊆ S^(D^2))
    (O : Orbit (R.blend (ambient v.alpha) i) ι (walkRadius u D)
      (D*speed i) (precision D i)) (bal : O.Balanced (2*blockSize D i) (rate u) D) :
    (((u:ℝ)^100)⁻¹)^2 < 4*O.hit R (O.M (2*blockSize D i)) := by
  let k := blockSize D i
  let Q := ambient v.alpha
  let P := R.blend Q i
  have bound : P.dom ⊆ S^(D^2) := union_subset sub
    (pow_subset_pow_right v.alpha.unit (h.dt.trans (Nat.le_self_pow (by decide) _)))
  have qs : Q.dom ⊆ P.dom := subset_union_right
  have ps : P.Symm := Law.blend_symm sym (ambient_symm _) _
  obtain ⟨j,lo,hj,c⟩ := h.noise_level v qs bound hi
  have kn : 0 < k := h.block_pos i
  have jr : (u:ℝ)^121 ≤ j := by
    exact (h.rsmall (by decide)).trans (Nat.cast_le.mpr
      ((Nat.le_self_pow (by decide : 500 ≠ 0) _).trans lo))
  have jp : 0 < j := (pow_pos h.dp _).trans_le lo
  have j1 : 1 ≤ (j:ℝ) := by exact_mod_cast jp
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast kn
  have up := h.rup
  have kp := Nat.cast_pos (α := ℝ) |>.mpr kn
  let θ := (u:ℝ)^30/(j*k)
  have th : 0 ≤ θ := by unfold θ; positivity
  by_contra! small
  have test := O.test_cost (Law.blend_dominated R Q i) ps qs kn (h.block_big i)
    (Nat.le_mul_of_pos_left k jp) (h.block_limit hi hj) (by positivity) small th
  have g := mixed_gain h.rbig j1 k1 (h.prec_pos i).le bal.share
    (h.drift_price hj i) (h.width_price i)
  have price := mixed_price h.rbig j1 jr kp c
  rw [Nat.cast_mul] at test
  exact price.not_ge ((mul_le_mul_of_nonneg_left g th).trans test)

theorem hit_high (v : Ready S u D) (hi : i ≤ lastIndex u)
    (sym : R.Symm) (sub : R.dom ⊆ S^(D^2))
    (O : Orbit (R.blend (ambient v.alpha) i) ι (walkRadius u D)
      (D*speed i) (precision D i)) (bal : O.Balanced (2*blockSize D i) (rate u) D) :
    8 ≤ ((u^400:ℕ):ℝ)*O.hit R (O.M (2*blockSize D i)) := by
  have up := h.rup
  have t := h.hit_lower v hi sym sub O bal
  have a : 32 ≤ (u:ℝ)^400 * (((u:ℝ)^100)⁻¹)^2 := by
    field_simp
    exact (by linarith only [h.rbig] : 32 ≤ (u:ℝ)).trans
      ((pow_one _).symm.le.trans (pow_le_pow_right₀ h.ru1 (by decide)))
  rw [Nat.cast_pow]
  linarith only [a,mul_lt_mul_of_pos_left t (pow_pos up 400)]

end BGT.Gap.Frame
