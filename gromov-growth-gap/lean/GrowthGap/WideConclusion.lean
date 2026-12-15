module
public import GrowthGap.WideLift

/-! Obtain short generators in the original group by pulling the
series back through the quotient, then lift with one shared budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup Classical
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {D n t : ℕ}

set_option exponentiation.threshold 3000000000

theorem Scale.room_back (h : Scale n D) (hi : t ≤ D^2) :
    4*t ≤ radius D ∧ t*width D ≤ radius D := by
  constructor
  · apply (Nat.mul_le_mul (by have := h.dlarge; omega : 4 ≤ D) hi).trans
    rw [← pow_succ']
    exact h.radius_room (by decide)
  apply (Nat.mul_le_mul_right _ hi).trans
  rw [width,← pow_add]
  exact h.radius_room (by decide)

theorem series_back {F : Type} [Group F] [DecidableEq F] {T : Finset G} {R W : ℕ}
    (s : Alphabet S) (top : gen S = ⊤) (tp : 0 < t)
    (q : G →* F) (sur : Function.Surjective q) (ker : gen T = q.ker)
    (sub : T ⊆ S^R) (d : FiniteDown (gen T)) (hi : t*W ≤ R)
    (chain : Built (((S^t).image q)^W) (gen ((S^t).image q))) :
    ∃ k, ShortSeries (S^R) k (⊤ : Subgroup G) := by
  have room : ((S^t).image q)^W ⊆ (S^R).image q := by
    rw [← image_pow,← pow_mul]
    exact image_mono _ (pow_subset_pow_right s.unit hi)
  have lift := chain.pullback q sur ker sub d room
  rwa [power_image_gen q s top sur tp,Subgroup.comap_top] at lift

namespace Wide
variable (v : Wide S n D)
include v

theorem series (top : gen S = ⊤) : ∃ k, ShortSeries (S^(radius D)) k (⊤ : Subgroup G) := by
  obtain ⟨t,w⟩ := v.start
  obtain ⟨T,ts,norm,d,dense,a⟩ := v.cleanup top w
  let q := QuotientGroup.mk' (gen T)
  have ker : gen T = q.ker := (QuotientGroup.ker_mk' _).symm
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have ready := v.bounded w q ts ker.le dense a
  obtain ⟨le,hi⟩ := v.h.room_back w.hi
  exact series_back v.s top (v.h.dp.trans_le w.lo) q sur ker
    (ts.trans (pow_subset_pow_right v.s.unit le)) d hi ready.series

theorem discrete (top : gen S = ⊤) :
    PowerRank (⊤ : Subgroup G) n ∧ Virtual (⊤ : Subgroup G) := by
  obtain ⟨i,chain⟩ := v.series top
  obtain ⟨j,hj,_,rk,virt⟩ := v.lift chain
  exact ⟨rk.mono hj,virt⟩

end Wide
end BGT.Gap.Squared
