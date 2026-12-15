module
public import GrowthGap.FactorDegree

/-! Scale for finite actions on fewer than m small simple factors. -/

@[expose] public section
namespace BGT.Factors
open Diameter

def actionPower (b : ℕ) := (b+1)^4*10^112
def barrier (m b : ℕ) := (2*m)^actionPower b
def exponent (b : ℕ) := (b+1)^4*10^115
def maximum (m b : ℕ) := (m*b^b)^b

variable {b m : ℕ}

theorem power_fit (b : ℕ) :
    (1+4+b^2+(1+b^2)*b)*(primCost b+1000) ≤ actionPower b := by
  unfold primCost actionPower
  ring_nf
  gcongr <;> norm_num

theorem radius_fit (b : ℕ) : (1+actionPower b)*300 ≤ exponent b := by
  unfold exponent actionPower
  have t : 1 ≤ (b+1)^4 := Nat.pow_pos (by omega)
  omega

theorem action_high (b : ℕ) : 1 ≤ actionPower b ∧ b ≤ actionPower b := by
  have t : b+1 ≤ actionPower b := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ (by decide))
  omega

theorem barrier_high (p : 1 ≤ m) (b : ℕ) : m ≤ barrier m b ∧ b ≤ barrier m b := by
  have h := action_high b
  have le : 2 ≤ 2*m := by omega
  exact ⟨(show m ≤ 2*m by omega).trans (Nat.le_self_pow (by omega : actionPower b ≠ 0) _),
    (Nat.lt_two_pow_self (n := b)).le.trans ((Nat.pow_le_pow_right (by decide) h.2).trans
      (Nat.pow_le_pow_left le _))⟩

theorem barrier_fit (p : 1 ≤ m) (b : ℕ) :
    (2*(m^4+1)*b^b*maximum m b)^(primCost b+1000) ≤ barrier m b := by
  have two : 2 ≤ 2*m := by omega
  have md : m ≤ (2*m)^1 := by rw [pow_one]; omega
  have e : 2 ≤ (2*m)^1 := by rwa [pow_one]
  have u : m^4+1 ≤ (2*m)^4 := by
    have t : 1 ≤ m^4 := Nat.pow_pos p
    rw [mul_pow]
    omega
  have h : b^b ≤ (2*m)^(b^2) := by
    rw [sq,pow_mul]
    exact Nat.pow_le_pow_left ((Nat.lt_two_pow_self (n := b)).le.trans
      (Nat.pow_le_pow_left two _)) _
  have o : maximum m b ≤ (2*m)^((1+b^2)*b) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (times_power md h) _
  apply le_trans (Nat.pow_le_pow_left (times_power (times_power (times_power e u) h) o) _)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (power_fit b)

set_option exponentiation.threshold 400 in
theorem barrier_radius (p : 1 ≤ m) (b : ℕ) :
    Forest.radius (barrier m b) ≤ (2*m)^exponent b := by
  have e : 2 ≤ (2*m)^1 := by rw [pow_one]; omega
  have l : 2*barrier m b ≤ (2*m)^(1+actionPower b) := times_power e le_rfl
  apply le_trans (Nat.pow_le_pow_left l 300)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (radius_fit b)

end BGT.Factors
