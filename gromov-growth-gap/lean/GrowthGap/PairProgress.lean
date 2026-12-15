module
public import GrowthGap.PairUniform

/-! A quantitative lower bound for the mean score of a move, valid
for every current position below the stopping radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.MixedDetector
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D j : ℕ} (M : MixedDetector S u D)

theorem active_progress (small : M.B ⊆ S^(u.peak D)) (ne : M.cap ≠ 1) (le : j ≤ M.cap) :
    (M.R.law.walk j).avg (fun x => M.Z.flux x^2)*M.R.law.avg (fun s => M.O.q s^2) +
      2*(M.R.law.walk j).avg M.O.q*len (M.R.law.meanVec M.O.b) + (D:ℝ)⁻¹/4 ≤
      M.R.law.avg (fun s => M.Z.d s^2)/2 := by
  have b := mul_le_mul ((M.self.flux_walk small le).trans
    (M.h.tiny_mono (by decide : 2 ≤ 11990))) M.active_second
    (M.R.law.avg_nn fun _ _ => sq_nonneg _) (M.h.tiny_pos _).le
  have e : 1600*tiny D 2 ≤ (D:ℝ)⁻¹ := by
    simpa only [tiny,pow_one] using M.h.tiny_gap (by decide : 1 < 2)
      (by linarith only [M.h.rlarge] : 1600 ≤ (D:ℝ))
  linarith only [b,M.active_cross ne le,M.active_energy,e,M.h.tiny_pos 2]

theorem active_bias (ne : M.cap ≠ 1) :
    ((M.cap:ℝ)*len (M.R.law.meanVec M.O.b))^2 ≤ M.cap*(D:ℝ)⁻¹/8 := by
  have p := M.ap
  have q := M.h.rdp
  have e := (by linarith only [M.h.rlarge] : 128 ≤ (D:ℝ)).trans
    (le_self_pow₀ M.h.rd1 (by decide : 3 ≠ 0))
  have b : 128*((M.cap:ℝ)*D) ≤ M.a^2 := by
    apply le_trans _ (M.cap_small ne)
    rw [pow_succ (D:ℝ) 3]
    linarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (M.cap:ℝ)*D)]
  apply (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (len_nn _))
    (mul_le_mul_of_nonneg_left M.active_mean (Nat.cast_nonneg M.cap)) 2).trans
  have h : 0 < (M.cap:ℝ) := Nat.cast_pos.mpr M.cap_pos
  field_simp
  linarith only [b]

theorem variance (small : M.B ⊆ S^(u.peak D)) :
    M.cap*(D:ℝ)⁻¹/8 ≤ M.Z.var (M.R.law.walk M.cap) := by
  by_cases ne : M.cap = 1
  · rw [ne,Nat.cast_one]
    apply le_trans _ (M.Z.var_lazy M.lazy)
    linarith only [M.active_energy,inv_nonneg.mpr M.h.rdp.le]
  apply le_trans _ (M.Z.active_var M.active_dom (M.cap_in le_rfl)
    (fun _ hj => M.active_progress small ne hj.le))
  linarith only [M.active_bias ne]

theorem variance_large (small : M.B ⊆ S^(u.peak D)) :
    M.a^2*tiny D 6 ≤ M.Z.var (M.R.law.walk M.cap)/2 := by
  have p := M.h.rdp
  apply le_trans _ (div_le_div_of_nonneg_right (M.variance small) (by norm_num : (0:ℝ) ≤ 2))
  have e := mul_le_mul_of_nonneg_right (by linarith only [M.h.rlarge] : 32 ≤ (D:ℝ))
    (by positivity : 0 ≤ (M.cap:ℝ)*(D:ℝ)^4)
  have f : M.a^2 * 16 ≤ (M.cap:ℝ)*(D:ℝ)^5 := by
    rw [pow_succ]
    linarith only [e,M.cap_large]
  unfold tiny
  field_simp
  linarith only [f]

theorem drift_error {g : G} (b : M.Z.d g ≤ (D:ℝ)^120*M.a) :
    4*M.cap*precision D M.i*M.Z.d g ≤ M.a^2*tiny D 10 := by
  have p := M.ap
  have q := M.h.rdp
  have e := M.h.prec_pos M.i
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left M.cap_le (by norm_num : (0:ℝ) ≤ 4)) e.le) b
    (M.Z.d_nonneg _) (by positivity)).trans
  have a : M.a * precision D M.i = tiny D 90000 := by
    change M.a * M.eta 90000 = _
    rw [M.eta_eq,mul_inv_cancel_left₀ p.ne']
  have t := M.h.tiny_charge (by decide : 120+10 < 90000)
    (by linarith only [M.h.rlarge] : 4 ≤ (D:ℝ))
  rw [← a] at t
  linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg M.a)]

theorem progress (small : M.B ⊆ S^(u.peak D)) {g : G} (b : M.Z.d g ≤ (D:ℝ)^120*M.a) :
    M.a^2*tiny D 10 ≤ M.pairs.avg (M.Z.gain g) := by
  have hi := M.h.tiny_gap (by decide : 6 < 10) (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ))
  apply le_trans _ (M.Z.coupled_gain g (M.cap_in le_rfl) M.cap_half)
  linarith only [M.variance_large small,M.drift_error b,
    mul_le_mul_of_nonneg_left hi (sq_nonneg M.a)]

end BGT.Gap.MixedDetector
