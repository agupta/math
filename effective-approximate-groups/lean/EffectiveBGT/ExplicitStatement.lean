module
public import EffectiveBGT.Statement

@[expose] public section
namespace BGT
open Local

def Theorem11 : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        (A.card : ℝ) ≤ (2 : ℝ) ^ (k ^ 10000000) * P.card ∧
        r ≤ k ^ 1300000 ∧ s ≤ k ^ 1300000 ∧
        C ≤ (2 : ℝ) ^ (k ^ 10000000) ∧
        CosetNormal L P r s C

def Theorem11Sharp : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        (A.card : ℝ) ≤ (2 : ℝ) ^ (k ^ 529) * P.card ∧
        r ≤ k ^ 261 ∧ s ≤ k ^ 261 ∧
        C ≤ (2 : ℝ) ^ (k ^ 262) ∧
        CosetNormal L P r s C

end BGT
