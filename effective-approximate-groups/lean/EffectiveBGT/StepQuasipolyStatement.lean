module
public import EffectiveBGT.Statement
public import Mathlib.Data.Nat.Log

/-! Quasipolynomial size bounds with polylogarithmic rank and logarithmic step for
the 200-local form of Theorem 1.1. -/

@[expose] public section
namespace BGT

def Theorem11LogStep : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2^32) (Nat.clog 2 k)
    ∀ (G : Type) (L : Local G) (A : Finset G), L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        A.card ≤ 2^(u^69360001)*P.card ∧
        (∃ X ⊆ A, X.card ≤ 2^(u^69360001) ∧ (A : Set G) ⊆ L.pair X P) ∧
        r ≤ u^11560000 ∧ s ≤ r ∧ 2^s ≤ 4*k^7 ∧
        CosetNormal L P r s ((4:ℝ)^r)

end BGT
