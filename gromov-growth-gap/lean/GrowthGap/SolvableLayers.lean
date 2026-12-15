module
public import GrowthGap.SolvableLengthStatement
public import GrowthGap.SolvableCost
public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Tactic.Group

/-! Working with derived length bounds on subgroups and images. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open Subgroup Module Classical

variable {G F : Type} [Group G] [Group F] {H J : Subgroup G} {i j : ℕ}

theorem restrict_derived (h : Subgroup.derivedSeries G i ≤ H) (j : ℕ) :
    Subgroup.derivedSeries G (i+j) ≤ (Subgroup.derivedSeries H j).map H.subtype := by
  induction j with
  | zero =>
    rw [add_zero,Subgroup.derivedSeries_zero,← MonoidHom.range_eq_map,range_subtype]
    exact h
  | succ j ih =>
    rw [Nat.add_succ,Subgroup.derivedSeries_succ,Subgroup.derivedSeries_succ,map_commutator]
    exact commutator_mono ih ih

theorem restrict_bound {M : Type} [MulOneClass M] {f : G →* M}
    (h : Subgroup.derivedSeries G i ≤ H) (a : Subgroup.derivedSeries H j ≤ (f.comp H.subtype).ker) :
    Subgroup.derivedSeries G (i+j) ≤ f.ker := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := restrict_derived h j hx
  exact a hy

theorem image_bound (f : G →* F) (le : Subgroup.derivedSeries F i ≤ ⊥) :
    Subgroup.derivedSeries G i ≤ f.ker := by
  intro g hg
  exact le (Subgroup.map_derivedSeries_le_derivedSeries f i (mem_map_of_mem f hg))

theorem double_of_lt [Finite G] (lt : H < J) : 2*Nat.card H ≤ Nat.card J := by
  let L := H.subgroupOf J
  have ne : L ≠ ⊤ := by
    intro e
    apply lt.not_ge
    intro g hg
    show (⟨g,hg⟩ : J) ∈ L
    rw [e]; trivial
  have m := one_lt_index_of_ne_top ne
  have eq : Nat.card L = Nat.card H := Nat.card_congr (subgroupOfEquivOfLe lt.le).toEquiv
  rw [← eq]
  exact (Nat.mul_le_mul_right _ m).trans_eq L.index_mul_card

theorem finite_length (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (sz : Nat.card G ≤ 2^i) : Subgroup.derivedSeries G i ≤ ⊥ := by
  by_contra bad
  have low (j : ℕ) (ne : Subgroup.derivedSeries G j ≠ ⊥) :
      2^j * Nat.card (Subgroup.derivedSeries G j) ≤ Nat.card G := by
    induction j with
    | zero => simp
    | succ j ih =>
      have t : Subgroup.derivedSeries G j ≠ ⊥ := fun e => ne (le_bot_iff.mp
        ((Subgroup.derivedSeries_antitone G (Nat.le_succ j)).trans e.le))
      have lt := Group.IsSolvable.commutator_lt_of_ne_bot t
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (double_of_lt lt)).trans (ih t)
  have ne : Subgroup.derivedSeries G i ≠ ⊥ := fun e => bad e.le
  have h := (one_lt_card_iff_ne_bot _).mpr ne
  exact (lt_irrefl _ ((lt_mul_of_one_lt_right (by positivity : 0 < 2^i) h).trans_le
    ((low i ne).trans sz)))

theorem finite_image [Finite G] [Group.IsSolvable G] (f : G →* F) (sz : Nat.card f.range ≤ 2^i) :
    Subgroup.derivedSeries G i ≤ f.ker := by
  let : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  let : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
  have h := image_bound f.rangeRestrict (finite_length _ sz)
  intro x hx
  exact congrArg Subtype.val (show f.rangeRestrict x = 1 from h hx)

/-- The induction hypothesis covers arbitrary fields. -/
def Smaller (n : ℕ) : Prop :=
  ∀ {K G V : Type} [Field K] [Group G] [Finite G] [Group.IsSolvable G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V),
    finrank K V < n → Subgroup.derivedSeries G (cost (finrank K V)) ≤ ρ.ker

end BGT.LinearLength
