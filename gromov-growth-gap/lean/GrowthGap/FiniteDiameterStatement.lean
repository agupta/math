module
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! A polynomial diameter bound for groups with bounded simple sections. -/

@[expose] public section
namespace BGT
open scoped Pointwise

/-- All simple quotients of subgroups have order at most b. -/
def SmallSections (G : Type) [Group G] (b : ℕ) : Prop :=
  ∀ (H : Subgroup G) (T : Type) [Group T] [IsSimpleGroup T] (f : H →* T),
    Function.Surjective f → Nat.card T ≤ b

/-- This formulation of a faithful primitive action of degree s uses
a core-free maximal subgroup of index s. -/
def PrimitiveDiameterBound : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [DecidableEq G] (b : ℕ), 2 ≤ b → SmallSections G b →
    ∀ H : Subgroup G, IsCoatom H → H.normalCore = ⊥ →
      ∀ X : Finset G, 1 ∈ X → (∀ x ∈ X, x⁻¹ ∈ X) → Subgroup.closure (X : Set G) = ⊤ →
        ∀ x : G, x ∈ X^(H.index ^ ((4*b+4)*10^109))

/-- The order bound E may be chosen to be the maximum element order.
The exponent of the diameter bound depends only on the simple section bound. -/
def FiniteDiameterBound : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [DecidableEq G] (b m E : ℕ),
    2 ≤ b → SmallSections G b → Nat.card G < 2^m → (∀ g : G, orderOf g ≤ E) →
    ∀ X : Finset G, 1 ∈ X → (∀ x ∈ X, x⁻¹ ∈ X) → Subgroup.closure (X : Set G) = ⊤ →
      ∀ x : G, x ∈ X^((2*m*b^b*E)^((4*b+4)*10^109+1000))

end BGT
