module
public import GrowthGap.WideConclusion
public import GrowthGap.GrowthBalls

/-! Single-radius interpolation for relative logarithmic square growth. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Real
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G} {R n : ℕ}

set_option exponentiation.threshold 3000000000

theorem wide_interpolate (pos : 0 < (R:ℝ)) (high : (10:ℝ)^221 < log R) :
    ∃ n : ℕ, 10^40 ≤ n ∧ wideRadius (base n) ≤ R ∧
      (n:ℝ) ≤ log R / 10^110 ∧
      exp ((log R)^2 / 10^222) < ((2^(n^2):ℕ):ℝ) := by
  let n := ⌊log R / 10^110⌋₊
  have lp : 0 < log R := lt_trans (by norm_num) high
  have up : (n:ℝ) ≤ log R / 10^110 := Nat.floor_le (by positivity)
  have lo : log R / 10^110 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have big : (10:ℝ)^40 ≤ n := by linarith only [lo,high]
  have np : 0 < (n:ℝ) := by linarith only [big]
  have cap : log R ≤ 2*10^110*n := by linarith only [lo,big]
  have low : 1/2 ≤ log 2 := by
    have e := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at e
    linarith
  have high2 : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨n,by exact_mod_cast big,?_,up,?_⟩
  · have a : (wideRadius (base n):ℝ) ≤ R := by
      have rp : 0 < (wideRadius (base n):ℝ) := Nat.cast_pos.mpr (pow_pos (base_pos _) _)
      rw [← log_le_log_iff rp pos,wideRadius,Nat.cast_pow,log_pow,base,Nat.cast_pow,log_pow,bits]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left high2 np.le,up]
    exact Nat.cast_le.mp a
  rw [Nat.cast_pow,Nat.cast_ofNat,← log_lt_log_iff (exp_pos _) (by positivity),
    log_exp,log_pow,Nat.cast_pow]
  linarith only [pow_le_pow_left₀ lp.le cap 2,mul_le_mul_of_nonneg_left low
    (sq_nonneg (n:ℝ)),pow_pos np 2]

theorem wide_cases (s : Alphabet S) (top : gen S = ⊤) (big : 16 ≤ R)
    (vol : ((S^R).card:ℝ) ≤ exp ((log R)^2 / 10^222)*S.card) :
    Finite G ∨ ∃ n : ℕ, Wide S n (base n) ∧ (n:ℝ) ≤ log R / 10^110 := by
  have one : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have pos : 0 < (R:ℝ) := zero_lt_one.trans_le one
  rcases le_or_gt (log R) (10^221) with lo|hi
  · have b : (log R)^2 / 10^222 ≤ log R * (1/2) := by
      linarith only [mul_le_mul_of_nonneg_left lo (log_nonneg one),log_nonneg one]
    have cap : exp ((log R)^2 / 10^222) ≤ (R:ℝ)^((1:ℝ)/2) := by
      rw [Real.rpow_def_of_pos pos]
      exact exp_le_exp.mpr b
    exact Or.inl (Balls.small_growth s.unit s.inv top big le_rfl
      (vol.trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _))))
  obtain ⟨n,large,rad,up,strict⟩ := wide_interpolate pos hi
  have p := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr ⟨_,s.unit⟩)
  have bd := vol.trans_lt (mul_lt_mul_of_pos_right strict p)
  rw [← Nat.cast_mul] at bd
  exact Or.inr ⟨n,⟨⟨large,rfl⟩,s,(card_at s rad).trans_lt (Nat.cast_lt.mp bd)⟩,up⟩

end BGT.Gap.Squared
