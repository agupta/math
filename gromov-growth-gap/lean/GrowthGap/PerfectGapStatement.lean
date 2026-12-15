module
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

/-! A stretched exponential reduction for arbitrary groups. -/

@[expose] public section
namespace BGT
open scoped Pointwise commutatorElement

/-- Under a one-ball volume cap, a logarithmic term of the derived
series is perfect and short-generated. Its quotient is virtually
nilpotent. The integer parameter m counts binary digits. -/
def ShortPerfectReduction : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ m : ℕ, 1 ≤ m → (S^((2*m)^256)).card < 2^m →
    let d := 80*(Nat.log 2 m + 1)
    let D := Subgroup.derivedSeries G d
    Subgroup.derivedSeries G (d-1) = D ∧ ⁅D,D⁆ = D ∧ Group.FG D ∧
    (∃ T : Finset G, T ⊆ S^((2*m)^241) ∧ Subgroup.closure (T : Set G) = D) ∧
    (∃ N : Subgroup (G ⧸ D), N.FiniteIndex ∧ Group.IsNilpotent N) ∧
    (Finite D → ∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N)

/-- The only possible obstruction is an infinite finitely generated
perfect derived subgroup with virtually nilpotent quotient. -/
def StretchedPerfectObstruction : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 1 ≤ R →
    ((S^R).card : ℝ) ≤ Real.exp ((R:ℝ)^((1:ℝ)/256)/8) →
    (¬∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N) →
    ∃ d : ℕ, d ≤ 80*(Nat.log 2 R + 1) ∧
    let D := Subgroup.derivedSeries G d
    Infinite D ∧ Group.FG D ∧ ⁅D,D⁆ = D ∧
    (∃ T : Finset G, T ⊆ S^R ∧ Subgroup.closure (T : Set G) = D) ∧
    ∃ N : Subgroup (G ⧸ D), N.FiniteIndex ∧ Group.IsNilpotent N

/-- A stretched exponential gap if finitely generated perfect normal
subgroups are finite. -/
def StretchedPerfectGap : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    (∀ D : Subgroup G, D.Normal → Group.FG D → ⁅D,D⁆ = D → Finite D) →
    ∀ R : ℕ, 1 ≤ R →
    ((S^R).card : ℝ) ≤ Real.exp ((R:ℝ)^((1:ℝ)/256)/8) →
    ∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N

/-- In particular, separation by soluble quotients suffices, with no
depth or order bound on the separating images. -/
def StretchedResidualGap : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    (∀ g : G, g ≠ 1 → ∃ (F : Type) (_ : Group F) (_ : Group.IsSolvable F) (q : G →* F), q g ≠ 1) →
    ∀ R : ℕ, 1 ≤ R →
    ((S^R).card : ℝ) ≤ Real.exp ((R:ℝ)^((1:ℝ)/256)/8) →
    ∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N

end BGT
