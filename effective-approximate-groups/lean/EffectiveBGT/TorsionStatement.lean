module
public import EffectiveBGT.TotalGroup

@[expose] public noncomputable section
namespace BGT
open scoped Pointwise
open Classical

/-- One finite subgroup works for all slices and all bounds on element orders.
In particular, take Y = A when the orders in the square are bounded by N. -/
def BoundedTorsion : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1:G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A^3 ∧ (X.card:ℝ) ≤ K ∧ A^2 ⊆ X*A) →
      ∃ (H : Subgroup G) (P : Finset G), (P : Set G) = H ∧ P.Nonempty ∧ P ⊆ A^4 ∧
        CosetNormal (Global.total G) P 0 0 1 ∧
        ∀ (N : ℕ) (Y : Finset G), Y ⊆ A →
          (∀ x ∈ Y, ∀ y ∈ Y, ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ (x⁻¹*y)^n = 1) →
          let M := k^4 * 2^(k^260 * (Nat.clog 2 N + 1))
          Y.card ≤ M * P.card ∧ (Y.image (QuotientGroup.mk (s := H))).card ≤ M

end BGT
