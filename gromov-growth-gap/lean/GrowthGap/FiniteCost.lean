module
public import GrowthGap.FiniteShort

/-! Polynomial cost of the descent through transitive actions. -/

@[expose] public section
namespace BGT.Diameter

def reach (b m n : ℕ) := m*b^b*n^(primCost b+12)

variable {b m n k j s : ℕ}

theorem reach_base (big : 2 ≤ b) (p : 1 ≤ n) : m ≤ reach b m n :=
  (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < b) b)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos p))

theorem reach_init (pos : 1 ≤ m) (p : 1 ≤ n) : b^b ≤ reach b m n :=
  (Nat.le_mul_of_pos_left _ pos).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos p))

theorem reach_mono (b m : ℕ) (le : j ≤ n) : reach b m j ≤ reach b m n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

theorem reach_step (two : 2 ≤ s) (sk : s ≤ k) (t : j*k ≤ n) (b m : ℕ) :
    (2*s^primCost b+1)*(reach b m j*k^8) ≤ reach b m n := by
  have p := two.trans sk
  have one : 1 ≤ k^primCost b := Nat.pow_pos (by omega)
  have f : 2*s^primCost b+1 ≤ k^(primCost b+4) := by
    have d := Nat.pow_le_pow_left sk (primCost b)
    have h := Nat.mul_le_mul_left (k^primCost b)
      (Nat.pow_le_pow_left p 4)
    rw [pow_add]
    norm_num at h
    omega
  apply le_trans (Nat.mul_le_mul_right _ f)
  apply le_trans _ (reach_mono b m t)
  unfold reach
  rw [mul_pow,pow_add k,pow_add k]
  exact le_of_eq (by ring)

end BGT.Diameter
