module
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

/-! Single-radius stretched exponential gaps using finite quotients.
There is no bound on the number, order or derived length of the images. -/

@[expose] public section
namespace BGT
open scoped Pointwise commutatorElement

/-- A nontrivial image with a uniform bound b on all simple sections. -/
def SectionVisible {G : Type} [Group G] (P : Subgroup G) (b : ℕ) : Prop :=
  ∃ (F : Type) (_ : Group F) (_ : Finite F) (q : G →* F), (¬P ≤ q.ker) ∧
    ∀ (H : Subgroup F) (T : Type) [Group T] [IsSimpleGroup T] (f : H →* T),
      Function.Surjective f → Nat.card T ≤ b

/-- For any b, under the displayed cap each counterexample has a single
infinite finitely generated perfect normal subgroup killed simultaneously
by all homomorphisms to finite groups with simple sections of size at most b. -/
def StretchedSectionObstruction : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    1 ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ b R : ℕ, 2 ≤ b → 1 ≤ R →
    ((S^R).card : ℝ) ≤ Real.exp ((R:ℝ)^((1:ℝ)/(((b:ℝ)+1)^4*10^115))/8) →
    (¬∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N) →
    ∃ P : Subgroup G, P.Normal ∧ Group.FG P ∧ Infinite P ∧ ⁅P,P⁆ = P ∧ ¬SectionVisible P b

/-- Separation by finite groups with bounded simple sections suffices. -/
def StretchedSectionGap : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    1 ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ b : ℕ, 2 ≤ b →
    (∀ g : G, g ≠ 1 → ∃ (F : Type) (_ : Group F) (_ : Finite F) (q : G →* F), q g ≠ 1 ∧
      ∀ (H : Subgroup F) (T : Type) [Group T] [IsSimpleGroup T] (f : H →* T),
        Function.Surjective f → Nat.card T ≤ b) →
    ∀ R : ℕ, 1 ≤ R →
    ((S^R).card : ℝ) ≤ Real.exp ((R:ℝ)^((1:ℝ)/(((b:ℝ)+1)^4*10^115))/8) →
    ∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N

/-- A rooted tree described using a parent map, with at most d children
at every vertex. The action need not be transitive on any level. -/
def StretchedTreeGap : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    1 ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (X : Type) [MulAction G X] (root : X) (p : X → X),
    p root = root → (∀ x, ∃ n : ℕ, p^[n] x = root) →
    (∀ x, let C := {y : X | y ≠ root ∧ p y = x}
      C.Finite ∧ C.ncard ≤ d) →
    (∀ g : G, g • root = root) → (∀ (g : G) x, p (g • x) = g • p x) →
    (∀ g : G, g ≠ 1 → ∃ x : X, g • x ≠ x) →
    ∀ R : ℕ, 1 ≤ R →
    ((S^R).card : ℝ) ≤ Real.exp ((R:ℝ)^((1:ℝ)/(((d.factorial:ℝ)+1)^4*10^115))/8) →
    ∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N

end BGT
