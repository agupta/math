module
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! A simultaneous quotient obstruction for all groups. -/

@[expose] public section
namespace BGT
open scoped Pointwise commutatorElement

/-- All normal subgroups of F have diameter at most D, uniformly
in their symmetric generating sets. This includes F itself. -/
def NormalDiameter (F : Type) [Group F] (D : ℕ) : Prop :=
  ∀ [DecidableEq F] (X : Finset F),
    1 ∈ X → (∀ x ∈ X, x⁻¹ ∈ X) → (Subgroup.closure (X : Set F)).Normal →
    ∀ x ∈ Subgroup.closure (X : Set F), x ∈ X^D

/-- One perfect normal subgroup lies in the kernels of every
surjection to a group with bounded normal subgroup diameters. -/
def SimultaneousKernelGap : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    1 ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ m D : ℕ, 1 ≤ m → m ≤ D → (S^((2*D)^300)).card < 2^m →
    (¬∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N) →
    ∃ P : Subgroup G, P.Normal ∧ Group.FG P ∧ Infinite P ∧ ⁅P,P⁆ = P ∧
      (∃ X : Finset G, X ⊆ S^((2*D)^250) ∧ Subgroup.closure (X : Set G) = P) ∧
      ∀ (F : Type) [Group F] (q : G →* F), Function.Surjective q →
        NormalDiameter F D → P ≤ q.ker

/-- For a short-generated finite-index normal kernel, one needs no
diameter estimate. In particular it suffices to cover the image of
the original alphabet. The same subgroup P works throughout. -/
def ShortKernelGap : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    1 ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ m D : ℕ, 1 ≤ m → m ≤ D → (S^((2*D)^300)).card < 2^m →
    (¬∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N) →
    ∃ P : Subgroup G, P.Normal ∧ Group.FG P ∧ Infinite P ∧ ⁅P,P⁆ = P ∧
      (∃ X : Finset G, X ⊆ S^((2*D)^250) ∧ Subgroup.closure (X : Set G) = P) ∧
      (∀ K : Subgroup G, K.Normal → K.FiniteIndex → ∀ X : Finset G,
        X ⊆ S^(2*D+1) → Subgroup.closure (X : Set G) = K → P ≤ K) ∧
      ∀ (F : Type) [Group F] [DecidableEq F] (q : G →* F),
        (∀ g : G, q g ∈ (S.image q)^D) → P ≤ q.ker

end BGT
