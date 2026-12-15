module
public import GrowthGap.SquareReset

/-! Entering the fixed-alphabet argument. A stabilized ball already
gives the bottom of the series, even for an enormous finite group. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T X : Finset G} {n D L : ℕ}

set_option exponentiation.threshold 1000000000

theorem Ready.enter (v : Ready S n D) (ih : Safe (child n)) :
    ShortChain (S^(width D)) (gen S) ∨ ∃ T, Entry S T n D := by
  let L := restart D
  have h := v.h
  have dl : D ≤ L := h.restart_le
  have ul := h.nd.trans dl
  have lp : 0 < L := h.dp.trans_le dl
  have big : 1048576 ≤ n := by have := h.large; omega
  have cost : 16*L^15000 ≤ L^16000 := by
    refine (Nat.mul_le_mul_right _ (by omega : 16 ≤ L)).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right lp (by decide)
  by_cases exit : ∃ x ∈ S^(2*L^15000+1), x ∉ S^(2*L^15000)
  · right
    let P := Law.uniform S ⟨_,v.s.unit⟩
    have sym : P.Symm := Law.uniform_symm _ v.s.inv
    have ctrl : P.Controls L := Law.controls_uniform _ (by exact_mod_cast v.size.trans dl)
    have room : L^16000 ≤ radius D := h.restart_size.trans (Nat.pow_le_pow_right h.dp
      (by decide : 300000000 ≤ 1000000000))
    have cap : (P.dom^(L^16000)).card < 2^(n^2) := v.below room
    have bd : Fintype.card ↥(P.dom^(16*L^15000)) ≤ L^n := by
      rw [Fintype.card_coe]
      exact (card_at v.s cost).trans (cap.le.trans (v.enough.trans (Nat.pow_le_pow_left dl _)))
    obtain ⟨W⟩ := window_exists (P := P) (r := L^15000) v.s.unit v.s.inv (by positivity)
    obtain ⟨O⟩ := W.orbit_of_exit ctrl (by exact_mod_cast lp) sym exit (by positivity)
      (decay_scale big ul bd) (N := L^1201) (by positivity) (Nat.pow_le_pow_right lp (by decide))
    obtain ⟨Z,rk⟩ := uniform_rank h dl sym ctrl
      ((card_at v.s (Nat.pow_le_pow_right lp (by decide : 1201 ≤ 16000))).trans_lt cap) O
    exact initial_entry v.toSmall ih rfl rfl Z rk
  left
  push Not at exit
  apply ShortChain.start
  intro x hx
  exact v.s.pad (stable_ball v.s (fun _ hx => exit _ hx) _ hx)
    ((show 2*L^15000 ≤ L^16000 by omega).trans h.restart_size)

end BGT.Gap.Squared
