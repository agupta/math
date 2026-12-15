module
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A single-radius growth gap for arbitrary groups. The logarithm
is natural. The radius is an integer and the ball contains all
shorter words because the generating set contains the identity. -/

@[expose] public section
namespace BGT
open scoped Pointwise

/-- An absolute log-squared growth bound forces virtual nilpotence. -/
def LogSquaredGrowthGap : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 1 ≤ R →
    ((S^R).card : ℝ) ≤ Real.exp ((Real.log R)^2 / 10^220) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- A common set of generators for finite-index subgroups after
taking any fixed positive power of each generator. -/
def LogSquaredGrowthRank : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 1 ≤ R →
    ((S^R).card : ℝ) ≤ Real.exp ((Real.log R)^2 / 10^220) →
    ∃ T : Finset G, (T.card : ℝ) ≤ Real.log R / 10^109 ∧
      ∀ p : ℕ, 0 < p → (Subgroup.closure (↑(T.image (fun g => g^p)) : Set G)).FiniteIndex

/-- If every element of the ball has small order, the whole group
is already contained in the ball. -/
def LogSquaredGrowthDiameter : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 1 ≤ R →
    ((S^R).card : ℝ) ≤ Real.exp ((Real.log R)^2 / 10^220) →
    (∀ x ∈ S^R, ∃ p : ℕ, 0 < p ∧ (p : ℝ) ≤ Real.exp (Real.log R / 10^110) ∧ x^p = 1) →
    ∀ x : G, x ∈ S^R

end BGT
