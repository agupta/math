module
public import GrowthGap.WideDescent

/-! Scheduling the long pools. Intrinsic growth of the active words
and extrinsic length of a conjugator are accounted for separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S A U : Finset G}
  {D n C i j a t : ℕ}

set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000000

def fringe (D j : ℕ) := 2*j*strip D

namespace Scale
variable (h : Scale n D)
include h

theorem fringe_cap (hj : j ≤ rounds n) : fringe D j ≤ D^110012 := by
  have b := hj.trans (h.many.trans h.seed_le)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul h.dt b)).trans
  rw [← sq,strip,← pow_add]

theorem fringe_big (le : i ≤ D^110012) : 2*i+D ≤ long D := by
  have a := h.pow (by decide : 0 < 110012)
  exact (show 2*i+D ≤ D^110012*3 by omega).trans
    ((Nat.mul_le_mul_left _ (by have := h.dlarge; omega : 3 ≤ D)).trans
      ((pow_succ D 110012).symm.le.trans (Nat.pow_le_pow_right h.dp (by decide))))

theorem long_peak : long D ≤ (plan n).peak D := h.sized.max_pow (by decide)

theorem start_length : seed n^4*factor n^(rounds n) ≤ D := by
  rw [h.factor_eq]
  exact (Nat.mul_le_mul_left _ h.multiplicity).trans
    ((pow_succ _ _).symm.le.trans (h.sd (by decide)))

theorem lower_cost : 12*seed n+(seed n+seed n^3) ≤ seed n^4 := by
  have b : seed n ≤ seed n^3 := Nat.le_self_pow (by decide) _
  apply le_trans (b := seed n^3*14) (by omega)
  apply (Nat.mul_le_mul_left _ (by have := h.seed_big; omega : 14 ≤ seed n)).trans
  exact (pow_succ _ _).symm.le

theorem lower_size (s : Alphabet S) (v : Alphabet A)
    (as : A ⊆ S^C) (le : seed n^4 ≤ C) (sub : U ⊆ S^(seed n^3)) :
    lower S A U n ⊆ S^(C*factor n) := by
  let k := 0+12*seed n+(seed n+seed n^3)
  have ex : lower S A U n ⊆ (spin S A k)^(2*4^12) :=
    (spin_base s).trans (step_expand s v sub (seed n) 12 0)
  apply ex.trans (flatten_le s.unit (spin_sub s as k) ?_)
  have kc : k ≤ C := by unfold k; rw [zero_add]; exact h.lower_cost.trans le
  apply (Nat.mul_le_mul_right _ (by omega : 2*k+C ≤ C*3)).trans
  rw [mul_assoc,h.factor_eq]
  exact Nat.mul_le_mul_left _ (by decide)

theorem offset : 12*seed n+(seed n+seed n^3) ≤ strip D :=
  h.lower_cost.trans ((h.sd (by decide)).trans (h.pow (by decide)))

theorem series_room (li : fringe D j+strip D ≤ i)
    (l : a+t*seed n ≤ fringe D j+12*seed n) :
    a+t*seed n+(seed n+seed n^3) ≤ i := by
  have := h.offset
  omega

theorem expanded_wide (s : Alphabet S) (v : Alphabet A) (sub : U ⊆ S^(seed n^3))
    (li : fringe D j+strip D ≤ i)
    (p : t ≤ 12) (l : a+t*seed n ≤ fringe D j+12*seed n) :
    spin S (tier S (joinStep S A U n) (seed n) t) a ⊆ (spin S A i)^(factor n) := by
  have b := step_expand s v sub (seed n) t a
  have inc : 2*4^t ≤ factor n :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) p)).trans (by rw [h.factor_eq]; decide)
  exact b.trans ((pow_subset_pow_left (spin_mono s (h.series_room li l))).trans
    (pow_subset_pow_right (spin_alpha s v _).unit inc))

theorem long_words (s : Alphabet S) (v : Alphabet A) (sub : U ⊆ S^(seed n^3))
    (li : fringe D j+strip D ≤ i)
    (p : t ≤ 12) (l : a+t*seed n ≤ fringe D j+12*seed n) :
    spin S (tier S (joinStep S A U n) (seed n) t) a ⊆ (spin S A i)^D :=
  (h.expanded_wide s v sub li p l).trans (pow_subset_pow_right (spin_alpha s v _).unit
    (by have := h.dlarge; rw [h.factor_eq]; omega))

end Scale
end BGT.Gap.Squared
