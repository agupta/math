module
public import GrowthGap.LayerConclusion
public import GrowthGap.SquareBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Interpolate the binary volume threshold using the 256th root. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Gap Real
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G} {R : ℕ}

theorem extract (a : Alphabet S) (top : gen S = ⊤) (big : 1 ≤ R)
    (vol : ((S^R).card:ℝ) ≤ exp ((R:ℝ)^((1:ℝ)/256)/8)) :
    Finite G ∨ ∃ m : ℕ, Slow S m ∧ radius m ≤ R := by
  let t := (R:ℝ)^((1:ℝ)/256)
  have pos : 0 < (R:ℝ) := by exact_mod_cast big
  have tp : 0 < t := Real.rpow_pos_of_pos pos _
  have low : 1/2 ≤ log 2 := by
    have e := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at e
    linarith
  by_cases small : t < 2
  · have two : exp (t/8) < 2 := by
      rw [← log_lt_log_iff (exp_pos _) (by norm_num),log_exp]
      linarith
    have b : (S^R).card < 2 := by exact_mod_cast vol.trans_lt two
    have all (x : G) := Squared.small_ball a (by omega : (S^R).card ≤ R)
      x (by rw [top]; trivial)
    exact Or.inl (Finite.of_injective (fun x : G => (⟨x,all x⟩ : ↥(S^R)))
      (fun _ _ h => congrArg Subtype.val h))
  let m := ⌊t/2⌋₊
  have lo : t/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have up : (m:ℝ) ≤ t/2 := Nat.floor_le (by positivity)
  have mh : 1 ≤ m := by
    by_contra no
    rw [show m = 0 by omega,Nat.cast_zero] at lo
    linarith
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast mh
  have rad : radius m ≤ R := by
    have bound : (2*(m:ℝ))^256 ≤ R := by
      apply le_trans (pow_le_pow_left₀ (by positivity) (show (2:ℝ)*m ≤ t by linarith) 256)
      unfold t
      rw [← rpow_mul_natCast pos.le,show (1:ℝ)/256*((256:ℕ):ℝ)=1 by norm_num,rpow_one]
    unfold radius
    exact_mod_cast bound
  have lt : exp (t/8) < ((2^m:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← log_lt_log_iff (exp_pos _) (by positivity),
      log_exp,log_pow]
    linarith only [lo,h,mul_le_mul_of_nonneg_left low (show 0 ≤ (m:ℝ) by positivity)]
  exact Or.inr ⟨m,⟨a,top,mh,(card_le_card (pow_subset_pow_right a.unit rad)).trans_lt
    (Nat.cast_lt.mp (vol.trans_lt lt))⟩,rad⟩

end BGT.Layers
