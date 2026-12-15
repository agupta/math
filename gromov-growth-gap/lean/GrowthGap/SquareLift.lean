module
public import GrowthGap.SquareRun
public import GrowthGap.GapLift

/-! A single rank budget throughout the short chain. The lift through
a cyclic step needs slow conjugation for only 16^n powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup Classical
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S Y : Finset G}
  {n D : ℕ} {g : G}

set_option exponentiation.threshold 1000000000

theorem Scale.powers (h : Scale n D) : 16^n ≤ D := by
  rw [show (16:ℕ) = 2^4 by decide,← pow_mul,h.exp,base,bits]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))

theorem Scale.section_room (h : Scale n D) : 4^n*(width D*D^2) ≤ radius D := by
  have b := (Nat.pow_le_pow_left (by decide : 4 ≤ 16) n).trans h.powers
  apply (Nat.mul_le_mul_right _ b).trans
  rw [width,← pow_add,← pow_succ']
  exact h.radius_room (by decide)

namespace Small
variable (v : Small S n D)
include v

theorem section_scale (H : Subgroup G) :
    ∃ R : ℕ, width D*D^2 ≤ R ∧
      (sectionBall S H (4*R)).card ≤ 2^n*(sectionBall S H R).card := by
  let f := fun i : ℕ => (sectionBall S H (4^i*(width D*D^2))).card
  have a : 1 ≤ f 0 := card_pos.mpr ⟨1,section_spec.mpr ⟨one_mem_pow v.s.unit,H.one_mem⟩⟩
  have last : f n ≤ (2^n)^n := by
    rw [← pow_mul,← sq]
    exact (card_le_card (filter_subset _ _)).trans (v.below v.h.section_room).le
  obtain ⟨i,_,b⟩ := small_ratio f v.h.np a last
  refine ⟨4^i*(width D*D^2),Nat.le_mul_of_pos_left _ (by positivity),?_⟩
  unfold f at b
  rwa [pow_succ' 4 i,mul_assoc] at b

theorem adapted (ys : Y ⊆ S^(width D)) (gs : g ∈ S^(width D))
    (hg : g ∈ (Subgroup.normalizer (gen Y))) :
    ∃ B, Alphabet B ∧ gen B = gen Y ∧ Slow B g (16^n) := by
  obtain ⟨R,r,cap⟩ := v.section_scale (gen Y)
  let W := sectionBall S (gen Y) R
  let M := 16^n
  have lim : width D*(2^n*M) ≤ R :=
    (Nat.mul_le_mul_left _ ((Nat.mul_le_mul v.h.two_pow v.h.powers).trans_eq (sq D).symm)).trans r
  have z : (conjugates g W (2^n*M)*W).card ≤ 2^n*W.card :=
    (card_le_card (section_limit v.s gs hg lim)).trans cap
  obtain ⟨i,_,a⟩ := step_small (section_alpha v.s (gen Y) R) z
  refine ⟨_,alpha_conjugates g (section_alpha v.s (gen Y) R) (i*M),?_,a⟩
  apply le_antisymm (gen_le.mpr (fun _ hx => section_conjugates hg hx))
  have p := section_gen v.s ys ((Nat.le_mul_of_pos_right _ (pow_pos v.h.dp 2)).trans r)
  exact p.ge.trans (gen_mono (sub_conjugates _ _ _))

theorem extend (Y : Finset G) (ys : Y ⊆ S^(width D)) (g : G) (gs : g ∈ S^(width D))
    (norm : g ∈ (Subgroup.normalizer (gen Y))) (rk : PowerRank (gen Y) n) (virt : Virtual (gen Y)) :
    Virtual (extendBy (gen Y) g) := by
  obtain ⟨B,b,e,slow⟩ := v.adapted ys gs norm
  rw [← e] at norm rk virt ⊢
  exact slow_lift b norm virt rk slow

/-- The discrete gap also gives a linear bound on the power rank. -/
theorem discrete : PowerRank (gen S) n ∧ Virtual (gen S) := by
  have le : D ≤ width D := v.h.pow (by decide)
  obtain ⟨j,hj,_,rk,virt⟩ := v.series.lift v.s (v.h.two_pow.trans le) (v.h.dt.trans le)
    v.h.box_budget v.cap v.extend
  exact ⟨rk.mono hj,virt⟩

theorem generated (top : gen S = ⊤) : ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H := by
  obtain ⟨H,_,fi,nil⟩ := v.discrete.2
  rw [top] at fi
  exact ⟨H,fi.finiteIndex,nil⟩

end Small
end BGT.Gap.Squared
