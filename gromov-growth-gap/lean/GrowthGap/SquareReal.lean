module
public import GrowthGap.SquareLift

/-! Interpolate the discrete quadratic budget. A radius too small
for the induction has at most R elements in its R-ball and is
therefore already a diameter bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Real
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G} {R n : ℕ}

set_option exponentiation.threshold 1000000000

theorem interpolate (pos : 0 < (R:ℝ)) (high : (10:ℝ)^220 < log R) :
    ∃ n : ℕ, 10^40 ≤ n ∧ radius (base n) ≤ R ∧
      (n:ℝ) ≤ log R / 10^109 ∧ exp (log R / 10^110) ≤ ((2^n:ℕ):ℝ) ∧
      exp ((log R)^2 / 10^220) < ((2^(n^2):ℕ):ℝ) := by
  let n := ⌊log R / 10^109⌋₊
  have lp : 0 < log R := lt_trans (by norm_num) high
  have up : (n:ℝ) ≤ log R / 10^109 := Nat.floor_le (by positivity)
  have lo : log R / 10^109 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have big : (10:ℝ)^40 ≤ n := by linarith only [lo,high]
  have np : 0 < (n:ℝ) := by linarith only [big]
  have cap : log R ≤ 2*10^109*n := by linarith only [lo,big]
  have low : 1/2 ≤ log 2 := by
    have e := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at e
    linarith
  have high2 : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨n,by exact_mod_cast big,?_,up,?_,?_⟩
  · have a : (radius (base n):ℝ) ≤ R := by
      have rp : 0 < (radius (base n):ℝ) := Nat.cast_pos.mpr (pow_pos (base_pos _) _)
      rw [← log_le_log_iff rp pos,radius,Nat.cast_pow,log_pow,base,Nat.cast_pow,log_pow,bits]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left high2 np.le,up]
    exact Nat.cast_le.mp a
  · rw [Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff (exp_pos _) (by positivity),
      log_exp,log_pow]
    linarith only [cap,mul_le_mul_of_nonneg_left low np.le,np]
  rw [Nat.cast_pow,Nat.cast_ofNat,← log_lt_log_iff (exp_pos _) (by positivity),
    log_exp,log_pow,Nat.cast_pow]
  linarith only [pow_le_pow_left₀ lp.le cap 2,mul_le_mul_of_nonneg_left low
    (sq_nonneg (n:ℝ)),pow_pos np 2]

theorem cases (s : Alphabet S) (top : gen S = ⊤) (big : 1 ≤ R)
    (vol : ((S^R).card:ℝ) ≤ exp ((log R)^2 / 10^220)) :
    (∀ x : G, x ∈ S^R) ∨ ∃ n : ℕ, Small S n (base n) ∧ radius (base n) ≤ R ∧
      (n:ℝ) ≤ log R / 10^109 ∧ exp (log R / 10^110) ≤ ((2^n:ℕ):ℝ) := by
  have one : 1 ≤ (R:ℝ) := by exact_mod_cast big
  have pos : 0 < (R:ℝ) := zero_lt_one.trans_le one
  rcases le_or_gt (log R) (10^220) with lo|hi
  · have b : (log R)^2 / 10^220 ≤ log R := by
      rw [sq,div_le_iff₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left lo (log_nonneg one)
    have cap := (vol.trans (exp_le_exp.mpr b)).trans_eq (exp_log pos)
    exact Or.inl fun x => small_ball s (Nat.cast_le.mp cap) x (by rw [top]; trivial)
  obtain ⟨n,large,rad,up,ord,strict⟩ := interpolate pos hi
  exact Or.inr ⟨n,⟨⟨large,rfl⟩,s,(card_at s rad).trans_lt
    (Nat.cast_lt.mp (vol.trans_lt strict))⟩,rad,up,ord⟩

theorem finite_ball (all : ∀ x : G, x ∈ S^R) : Finite G :=
  Finite.of_injective (fun x : G => (⟨x,all x⟩ : ↥(S^R))) (fun _ _ h => congrArg Subtype.val h)

end BGT.Gap.Squared
