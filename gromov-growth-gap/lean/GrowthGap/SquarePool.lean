module
public import GrowthGap.SquareRounds

/-! A decreasing budget for ambient conjugators. In one step the
active word length grows by a fixed factor. The much longer tower
from the rotation kernel contributes only to conjugator length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S A T X U : Finset G}
  {n D i j t a : ℕ}

set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000000

def factor (n : ℕ) := min n (2^32)
def pool (S A : Finset G) (n i : ℕ) := spin S A (i*band n)
def first (S A U : Finset G) (n : ℕ) := spin S (cross A U) (n^2)
def descend (S A U : Finset G) (n : ℕ) := tier S (first S A U n) (n^2) 12

theorem pool_alpha (s : Alphabet S) (a : Alphabet A) (n i : ℕ) :
    Alphabet (pool S A n i) := spin_alpha s a _

theorem descend_alpha (s : Alphabet S) (a : Alphabet A) (u : Alphabet U) (n : ℕ) :
    Alphabet (descend S A U n) := tier_alpha s (spin_alpha s (cross_alpha a u) _) _ _

namespace Scale
variable (h : Scale n D)
include h

theorem seed_le : seed n ≤ D := by simpa using h.sd (by decide : 1 ≤ 1000)
theorem factor_eq : factor n = 2^32 := min_eq_right h.large

theorem factor_pos : 0 < factor n := by rw [h.factor_eq]; decide

theorem iterate (hj : j ≤ rounds n) : factor n^j ≤ D :=
  ((Nat.pow_le_pow_right h.factor_pos hj).trans (by rw [h.factor_eq]; exact h.multiplicity)).trans h.seed_le

theorem pool_room (hj : j ≤ rounds n) : j*band n ≤ D := by
  apply (Nat.mul_le_mul_right _ (hj.trans h.many)).trans
  rw [band,← pow_succ']
  exact h.sd (by decide)

theorem initial_room :
    (2*(rounds n*band n)+seed n^3)*factor n^(rounds n) ≤ D := by
  have b : rounds n*band n ≤ seed n^11 :=
    (Nat.mul_le_mul_right _ h.many).trans_eq (pow_succ' _ 10).symm
  have t := Nat.pow_le_pow_right h.sp (by decide : 3 ≤ 11)
  have f : 2*(rounds n*band n)+seed n^3 ≤ seed n^12 := by
    refine le_trans (b := seed n^11*3) (by omega) ?_
    rw [pow_succ (seed n) 11]
    exact Nat.mul_le_mul_left _ (by have := h.seed_big; omega)
  rw [h.factor_eq]
  apply (Nat.mul_le_mul f h.multiplicity).trans
  rw [← pow_succ]
  exact h.sd (by decide)

theorem step_offset : 12*n^2+(n^2+seed n^3) ≤ band n := by
  have b := h.sq_seed.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  apply le_trans (b := seed n^3*14) (by omega)
  apply (Nat.mul_le_mul_left _ (by have := h.seed_big; omega : 14 ≤ seed n)).trans
  rw [← pow_succ]
  exact Nat.pow_le_pow_right h.sp (by decide)

theorem step_room (l : a+t*n^2 ≤ j*band n+12*n^2) :
    a+t*n^2+(n^2+seed n^3) ≤ (j+1)*band n := by
  rw [Nat.succ_mul]
  have := h.step_offset
  omega

theorem expanded (s : Alphabet S) (v : Alphabet A) (sub : U ⊆ S^(seed n^3))
    (p : t ≤ 12) (l : a+t*n^2 ≤ j*band n+12*n^2) :
    spin S (tier S (first S A U n) (n^2) t) a ⊆ (pool S A n (j+1))^(factor n) := by
  have b := step_expand s v sub (n^2) t a
  have inc : 2*4^t ≤ factor n :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) p)).trans (by rw [h.factor_eq]; decide)
  exact b.trans ((pow_subset_pow_left (spin_mono s (h.step_room l))).trans
    (pow_subset_pow_right (pool_alpha s v _ _).unit inc))

theorem step_pool (s : Alphabet S) (v : Alphabet A) (sub : U ⊆ S^(seed n^3)) (j : ℕ) :
    pool S (descend S A U n) n j ⊆ (pool S A n (j+1))^(factor n) := by
  exact h.expanded (a := j*band n) (t := 12) (j := j) s v sub le_rfl le_rfl

theorem step_words (s : Alphabet S) (v : Alphabet A) (sub : U ⊆ S^(seed n^3))
    (p : t ≤ 12) (l : a+t*n^2 ≤ j*band n+12*n^2) :
    spin S (tier S (first S A U n) (n^2) t) a ⊆ (pool S A n (j+1))^D :=
  (h.expanded s v sub p l).trans (pow_subset_pow_right (pool_alpha s v _ _).unit
    (by have := h.dlarge; rw [h.factor_eq]; omega))

end Scale
end BGT.Gap.Squared
