module
public import GrowthGap.LayerDepth

/-! Integer word-length budget for the short derived series. -/

@[expose] public section
namespace BGT.Layers

def length (m : ℕ) := (2*m)^241
def radius (m : ℕ) := (2*m)^256

variable {m : ℕ}

theorem length_bound (hm : 1 ≤ m) : m*8^limit m ≤ length m := by
  have a : 2^(Nat.log 2 m + 1) ≤ 2*m := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have b := Nat.pow_le_pow_left a 240
  rw [← pow_mul] at b
  rw [length,pow_succ',show (8:ℕ) = 2^3 by decide,← pow_mul,
    show 3*limit m = (Nat.log 2 m+1)*240 by unfold limit; ring]
  exact Nat.mul_le_mul (by omega) b

theorem length_ge (hm : 1 ≤ m) : m ≤ length m :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 8))).trans (length_bound hm)

theorem radius_series (hm : 1 ≤ m) : 100*length m*m^3 ≤ radius m := by
  have b : 100*m^3 ≤ (2*m)^15 := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < 2*m) (by decide : 7 ≤ 15))
    rw [mul_pow]
    have low := Nat.pow_le_pow_right hm (by decide : 3 ≤ 7)
    exact Nat.mul_le_mul (by decide) low
  rw [radius,show (256:ℕ) = 241+15 by decide,pow_add,mul_comm 100,mul_assoc]
  exact Nat.mul_le_mul_left _ b

theorem radius_spin (hm : 1 ≤ m) : (2*m+length m)*m+length m ≤ radius m := by
  have ge := length_ge hm
  have b : m ≤ m^3 := Nat.le_self_pow (by decide) m
  have c := Nat.mul_le_mul_left (length m) b
  have a := Nat.mul_le_mul_right m ge
  have e := Nat.le_mul_of_pos_right (length m) hm
  apply le_trans _ (radius_series hm)
  rw [add_mul,mul_assoc 100,mul_assoc 2]
  omega

theorem radius_pool (hm : 1 ≤ m) : m*((2*m+1)*length m) ≤ radius m := by
  have a : 2*m+1 ≤ 3*m := by omega
  have b : m*(2*m+1) ≤ 100*m^3 := by
    have l := Nat.pow_le_pow_right hm (by decide : 2 ≤ 3)
    have h := Nat.mul_le_mul_left m a
    rw [show m*(3*m) = 3*m^2 by ring] at h
    omega
  apply le_trans _ (radius_series hm)
  rw [← mul_assoc,show 100*length m*m^3 = 100*m^3*length m by ring]
  exact Nat.mul_le_mul_right _ b

end BGT.Layers
