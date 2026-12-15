module
public import EffectiveBGT.Definitions

@[expose] public section
namespace BGT
open Local

/-- An isomorphism of the induced local multiplication tables. -/
def GlobalCopy {G : Type} (L : Local G) (V : Set G) : Prop :=
  ∃ (H : Type) (_ : Group H) (f : G → H), Set.InjOn f V ∧
    f L.e = 1 ∧ (∀ x ∈ V, f (L.inv x) = (f x)⁻¹) ∧
    ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, L.mul x y z ↔ f x * f y = f z

/-- Effective BGT 2.13. The embedding includes the fourth power. -/
def Theorem213 : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) (L : Local G) (A : Finset G), L.Approximate K A →
      ∃ B : Finset G, L.Approximate ((2:ℝ)^(k^270)) B ∧
        (B : Set G) ⊆ L.power A 4 ∧ L.power B 4 ⊆ L.power A 4 ∧
        A.card ≤ 2^(k^1100)*B.card ∧ GlobalCopy L (L.power B 4)

end BGT
