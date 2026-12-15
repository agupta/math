module
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! A reduction of an unrestricted growth gap to two explicit obstructions. -/

@[expose] public section
namespace BGT
open scoped Pointwise commutatorElement

/-- A radius-D ball in the simple group is small and proper. -/
def SlowSimpleBall (T : Type) [Group T] (m D : ℕ) : Prop :=
  ∃ (_ : DecidableEq T) (X : Finset T), 1 ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧
    Subgroup.closure (X : Set T) = ⊤ ∧ (X^D).card < 2^m ∧ ∃ x : T, x ∉ X^D

/-- A normal subgroup, possibly the whole group, has diameter greater than D
with respect to some symmetric generating set. -/
def LongNormalBall (M : Type) [Group M] (D : ℕ) : Prop :=
  ∃ (_ : DecidableEq M) (X : Finset M), 1 ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧
    (Subgroup.closure (X : Set M)).Normal ∧ ∃ x ∈ Subgroup.closure (X : Set M), x ∉ X^D

/-- Every counterexample has an infinite perfect normal subgroup with a
nonabelian simple quotient. Every such quotient T either has a small proper
ball or gives a finite quotient of G acting on fewer than m copies of T and
having large diameter in the original metric and a kernel that cannot be
generated within radius 2D+1. The final clause allows the action
to be taken through a prescribed separating quotient. -/
def SimpleFactorGap : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    1 ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ m D : ℕ, 1 ≤ m → m ≤ D → (S^((2*D)^300)).card < 2^m →
    (¬∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N) →
    ∃ P : Subgroup G, P.Normal ∧ Group.FG P ∧ Infinite P ∧ ⁅P,P⁆ = P ∧
      (∃ (T : Type) (_ : Group T) (_ : IsSimpleGroup T) (f : P →* T),
        Function.Surjective f) ∧
      ∀ (T : Type) [Group T] [IsSimpleGroup T] (f : P →* T), Function.Surjective f →
        ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ = ⊤ ∧
        (SlowSimpleBall T m D ∨
          (Finite T ∧ Nat.card T < 2^m ∧
            ∃ (ι : Type) (_ : Nonempty ι) (_ : Finite ι), Nat.card ι < m ∧
              ∃ (M : Subgroup (MulAut (ι → T))) (q : G →* M), Function.Surjective q ∧
                (∀ x, MulAut.conj x ∈ M) ∧
                (∀ i j : ι, ∃ g ∈ M, ∀ x : ι → T, g x i = x j) ∧
                (∀ [DecidableEq M], ∃ x : M, x ∉ (S.image q)^D) ∧
                (∀ X : Finset G, X ⊆ S^(2*D+1) → Subgroup.closure (X : Set G) ≠ q.ker) ∧
                ∀ K : Subgroup G, K.Normal → (∀ x : P, x.val ∈ K → f x = 1) → K ≤ q.ker))

end BGT
