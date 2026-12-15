module
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A relative single-radius growth gap for arbitrary groups. The logarithm
is natural. The radius is an integer and the ball contains all
shorter words because the generating set contains the identity. -/

@[expose] public section
namespace BGT
open scoped Pointwise

/-- A log-squared growth bound relative to the generating set forces virtual nilpotence. -/
def LogSquaredGrowthRelative : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S^R).card : ℝ) ≤ Real.exp ((Real.log R)^2 / 10^222) * S.card →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- A common set of generators for finite-index subgroups after
taking any fixed positive power of each generator. -/
def LogSquaredRelativeRank : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S^R).card : ℝ) ≤ Real.exp ((Real.log R)^2 / 10^222) * S.card →
    ∃ T : Finset G, (T.card : ℝ) ≤ Real.log R / 10^110 ∧
      ∀ p : ℕ, 0 < p → (Subgroup.closure (↑(T.image (fun g => g^p)) : Set G)).FiniteIndex

end BGT
