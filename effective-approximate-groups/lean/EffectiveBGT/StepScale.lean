module
public import EffectiveBGT.GateResolution

/-! A common radius for the second tower, the tiny generating set
in the patch and all the relevant commutator trees. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Local Local.Chart Local.Paths

def sideBits (E u : ℕ) := depth (2*E) + bits E u + 2*(2*E+1)
def side (E u : ℕ) := ((1:ℝ)/1000)/2^sideBits E u
def totalCuts (E u : ℕ) := sideBits E u + 34*(2*E)+2
def expense (E u : ℕ) := E*(totalCuts E u+1)

variable {r E u : ℕ}

theorem side_pos (E u : ℕ) : 0 < side E u := by unfold side; positivity

theorem side_linear (le : r ≤ 2*E) : side E u ≤ linearRadius r := by
  rw [side,linearRadius]
  exact div_le_div₀ (by norm_num) (by norm_num) (by positivity)
    (two_pow_mono (by unfold sideBits depth; omega))

theorem side_fit (E u : ℕ) : side E u ≤ (1/((2^bits E u:ℕ):ℝ))*radius (2*E) := by
  rw [side,Nat.cast_pow,Nat.cast_ofNat,radius,div_mul_eq_mul_div,one_mul,div_div (1/1000:ℝ),← pow_add]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (two_pow_mono (by unfold sideBits; omega))

theorem side_trees (le : r ≤ 2*E) : 4^(r+1)*side E u ≤ radius (2*E) := by
  rw [mul_comm,← le_div_iff₀ (by positivity),radius,div_div (1/1000:ℝ),
    show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_add,side]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (two_pow_mono (by unfold sideBits; omega))

theorem side_quarter (E u : ℕ) : (1/1000:ℝ)/2^totalCuts E u ≤
    (side E u / Chart.growth (2*E))/4 := by
  rw [side,div_div (1/1000:ℝ),div_div (1/1000:ℝ)]
  refine div_le_div_of_nonneg_left (by norm_num) (by have := growth_pos (2*E); positivity) ?_
  rw [totalCuts,pow_add,pow_add _ (sideBits E u)]
  norm_num only [show (2:ℝ)^2=4 by norm_num]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (growth_le_pow _) (by positivity)) (by norm_num)

end BGT.Layers
