module
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Quadratic bit losses for long roots are unavoidable already
in abelian groups. The bounds apply to arbitrary roots and to
their originating sets, whether or not they are subsets of A. -/

@[expose] public section
namespace BGT
open scoped Pointwise

def BoxRootObstruction : Prop :=
  ∀ n N : ℕ, 1 ≤ N →
    ∃ (G : Type) (_ : CommGroup G) (_ : DecidableEq G) (A Z : Finset G),
      (1:G) ∈ A ∧ (∀ x ∈ A, x⁻¹ ∈ A) ∧ Z ⊆ A ∧ Z.card ≤ 2^n ∧
      (∀ x ∈ Z, x⁻¹ ∈ Z) ∧ A^2 ⊆ Z*A ∧ A.card = (2*N+1)^n ∧
      ∀ d : ℕ, (∀ D : Finset G, D^N ⊆ A^d → D.card ≤ (2*d+1)^n) ∧
        (∀ X : Finset G, (X⁻¹*X)^N ⊆ A^d → X.card ≤ (d+1)^n)

def QuadraticRootObstruction : Prop :=
  ∀ n m : ℕ, ∃ (G : Type) (_ : CommGroup G) (_ : DecidableEq G) (A Z : Finset G),
    (1:G) ∈ A ∧ (∀ x ∈ A, x⁻¹ ∈ A) ∧ Z ⊆ A ∧ Z.card ≤ 2^n ∧
    (∀ x ∈ Z, x⁻¹ ∈ Z) ∧ A^2 ⊆ Z*A ∧
    (∀ D : Finset G, D^(2^(m+3)) ⊆ A^4 → 2^(m*n)*D.card ≤ A.card)

end BGT
