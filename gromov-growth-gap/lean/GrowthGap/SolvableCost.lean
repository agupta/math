module
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Dimension costs for the finite soluble linear group induction.
Only the logarithmic dependence is important. -/

@[expose] public section
namespace BGT.LinearLength

def cost (n : ℕ) := 64 * Nat.log 2 n + 4

variable {a b d n t h k r p : ℕ}

theorem cost_mono (ab : a ≤ b) : cost a ≤ cost b :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.log_mono_right ab)) _

theorem log_pair (ha : 0 < a) (hb : 0 < b) (le : a*b ≤ n) :
    Nat.log 2 a + Nat.log 2 b ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  exact (Nat.mul_le_mul (Nat.pow_log_le_self _ ha.ne') (Nat.pow_log_le_self _ hb.ne')).trans le

theorem cost_double (two : 2 ≤ n) (le : 2*k ≤ n) : cost k + 64 ≤ cost n := by
  cases k.eq_zero_or_pos with
  | inl z =>
    subst k
    exact (by decide : cost 0 + 64 ≤ cost 2).trans (cost_mono two)
  | inr pos =>
    have t := log_pair (by decide : 0 < 2) pos le
    rw [show Nat.log 2 2 = 1 by decide] at t
    unfold cost
    omega

theorem orbit_cost (bpos : 0 < b) (rpos : 0 < r) (dpos : 0 < d)
    (rt : 2^r ≤ t) (size : b*t*d ≤ n) :
    cost b + cost r + 1 + cost d + 2 ≤ cost n := by
  have tpos : 0 < t := (by positivity : 0 < 2^r).trans_le rt
  have x := log_pair bpos tpos le_rfl
  have y := log_pair (Nat.mul_pos bpos tpos) dpos size
  have u := Nat.le_log_of_pow_le (by decide : 1 < 2) rt
  have v := Nat.log_lt_self 2 rpos.ne'
  unfold cost
  omega

theorem log_space (pos : 0 < d) (le : h*d ≤ n) (big : 2*r ≤ h)
    (hr : 0 < r) : cost r + 1 + cost d + 2 ≤ cost n := by
  have a := cost_double (by omega : 2 ≤ h) big
  have b := log_pair (by omega : 0 < h) pos le
  unfold cost at *
  omega

theorem narrow_space (pos : 0 < d) (le : h*d ≤ n) (two : 2 ≤ h) :
    56 + 1 + cost d + 2 ≤ cost n := by
  have a : 2*d ≤ n := (Nat.mul_le_mul_right d two).trans le
  have b := cost_double (by omega) a
  omega

theorem quadratic_vs_power (a : 8 ≤ r) : 4*r^2 ≤ 2^r := by
  induction r, a using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ 2]
    nlinarith

theorem small_action (power : 2^r ≤ t) (limit : t ≤ h^2) (small : h < 2*r) :
    t^r ≤ 2^56 := by
  have low : r < 8 := by
    by_contra! hr
    have a := (quadratic_vs_power hr).trans (power.trans limit)
    nlinarith
  have t256 : t ≤ 2^8 := limit.trans ((Nat.pow_le_pow_left (by omega : h ≤ 14) 2).trans
    (by decide))
  exact (Nat.pow_le_pow_left t256 r).trans ((pow_mul 2 8 r).ge.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

end BGT.LinearLength
