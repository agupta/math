module
public import GrowthGap.FinitePeel

/-! A common polynomial bound for all stages of peeling normal subgroups. -/

@[expose] public section
namespace BGT.Diameter

variable {b m E d i j x y : ℕ}

theorem plus_power (p : 2 ≤ d) (a : x ≤ d^i) (b : y ≤ d^i) : x+y ≤ d^(i+1) := by
  rw [pow_succ]
  have h := Nat.mul_le_mul_left (d^i) p
  omega

theorem times_power (a : x ≤ d^i) (b : y ≤ d^j) : x*y ≤ d^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul a b

set_option exponentiation.threshold 1200 in
theorem poly_bound (big : 2 ≤ b) (p : 1 ≤ m) (q : 1 ≤ E) :
    m*peelCost b m E ≤ (2*m*b^b*E)^(primCost b+1000) := by
  let d := 2*m*b^b*E
  have b1 : 0 < b^b := pow_pos (by omega : 0 < b) _
  have db : 2*m*b^b ≤ d := Nat.le_mul_of_pos_right _ q
  have bm : 2*m ≤ d := (Nat.le_mul_of_pos_right _ b1).trans db
  have bp : 2 ≤ d := by omega
  have e : E ≤ d := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) b1)
  have bd : b^b ≤ d := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*m)).trans db
  have m1 : m+1 ≤ d := by omega
  have md : m ≤ d := by omega
  have mp : m ≤ d^1 := by rwa [pow_one]
  have ep : E ≤ d^1 := by rwa [pow_one]
  have sp : m+1 ≤ d^1 := by rwa [pow_one]
  have mono {i j : ℕ} (h : i ≤ j) : d^i ≤ d^j := Nat.pow_le_pow_right (by omega) h
  have sol : solCost m E ≤ d^243 :=
    times_power (times_power (Nat.pow_le_pow_left bm 241) ep) sp
  have fm : 2*(m*b^b) ≤ d := by rwa [← mul_assoc]
  have res : resCost b m E ≤ d^252 :=
    times_power (times_power (Nat.pow_le_pow_left fm 250) ep) sp
  have gen : 2*resCost b m E+1 ≤ d^254 :=
    plus_power bp (times_power (show 2 ≤ d^1 by rwa [pow_one]) res)
      (Nat.pow_pos (by omega))
  have sub : sectionCost b m E ≤ d^498 :=
    plus_power bp (res.trans (mono (by decide : 252 ≤ 497))) (times_power gen sol)
  have loc : locateRadius b m ≤ d^(primCost b+22) := by
    apply le_trans (times_power (times_power (times_power mp (show b^b ≤ d^1 by rwa [pow_one]))
      (Nat.pow_le_pow_left md (primCost b+12))) (Nat.pow_le_pow_left md 8))
    exact mono (by omega)
  have first : 2*m+locateRadius b m ≤ d^(primCost b+23) :=
    plus_power bp (bm.trans (show d ≤ d^(primCost b+22) from
      Nat.le_self_pow (by omega) _)) loc
  have one : peelCost b m E ≤ d^(primCost b+521) :=
    max_le (sol.trans (mono (by omega))) ((times_power first sub).trans (mono (by omega)))
  exact (times_power mp one).trans (mono (by omega))

end BGT.Diameter
