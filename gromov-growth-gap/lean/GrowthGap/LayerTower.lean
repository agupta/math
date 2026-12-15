module
public import GrowthGap.LayerBudget
public import GrowthGap.LayerStop
public import GrowthGap.ShortTower

/-! A short perfect term of the derived series under a single
stretched exponential bound. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Subgroup Finset Gap
open scoped Pointwise commutatorElement

variable {G : Type} [Group G]

theorem at_top (G : Type) [Group G] (i : ℕ) :
    derivedAt (⊤ : Subgroup G) i = Subgroup.derivedSeries G i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [derivedAt,ih,Subgroup.derivedSeries_succ]

variable [DecidableEq G] {S : Finset G} {m i : ℕ}

structure Slow (S : Finset G) (m : ℕ) : Prop where
  alphabet : Alphabet S
  top : gen S = ⊤
  pos : 1 ≤ m
  cap : (S^radius m).card < 2^m

namespace Slow
variable (s : Slow S m)
include s

theorem smaller {n : ℕ} (le : n ≤ radius m) : (S^n).card < 2^m :=
  (card_le_card (pow_subset_pow_right s.alphabet.unit le)).trans_lt s.cap

theorem short (le : i ≤ limit m) :
    ∃ T : Finset G, Alphabet T ∧ T ⊆ S^length m ∧ gen T = Subgroup.derivedSeries G i := by
  have sub : S ⊆ S^m := by
    simpa only [pow_one] using pow_subset_pow_right s.alphabet.unit s.pos
  have size := (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 8) le)).trans
    (length_bound s.pos)
  refine ⟨_,tier_alpha s.alphabet s.alphabet m i,
    (tier_size s.alphabet sub le_rfl i).trans (pow_subset_pow_right s.alphabet.unit size),?_⟩
  rw [tier_gen s.alphabet s.alphabet sub le_rfl (gen S).le_normalizer
    (s.smaller (radius_spin s.pos)) size,s.top,at_top]

theorem central (i : ℕ) (hi : i < limit m) :
    ⁅Subgroup.derivedSeries G (depth m),Subgroup.derivedSeries G i⁆ ≤ Subgroup.derivedSeries G (i+1) := by
  have le : stage m ≤ limit m := by
    have := limit_le m
    unfold depth at this
    omega
  obtain ⟨T,ts,t,tg⟩ := s.short le
  obtain ⟨X,_,x,xg⟩ := s.short hi.le
  exact short_central s.alphabet t x xg ts tg le_rfl (s.smaller (radius_pool s.pos))

theorem stop : Subgroup.derivedSeries G (limit m-1) = Subgroup.derivedSeries G (limit m) :=
  Layers.stop (limit_le m) (limit_pow m) s.central

theorem perfect : ⁅Subgroup.derivedSeries G (limit m),Subgroup.derivedSeries G (limit m)⁆ =
    Subgroup.derivedSeries G (limit m) := by
  have le := limit_le m
  calc
    _ = ⁅Subgroup.derivedSeries G (limit m-1),Subgroup.derivedSeries G (limit m-1)⁆ :=
      congrArg (fun H : Subgroup G => ⁅H,H⁆) s.stop.symm
    _ = _ := by rw [← Subgroup.derivedSeries_succ, Nat.sub_add_cancel (by omega : 1 ≤ limit m)]

theorem fg : Group.FG (Subgroup.derivedSeries G (limit m)) := by
  obtain ⟨T,_,_,e⟩ := s.short (le_refl _)
  rw [← e]
  exact gen_fg T

end Slow
end BGT.Layers
