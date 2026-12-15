module
public import GrowthGap.SimpleMaps
public import GrowthGap.SolvableAffine

/-! Descending a conjugation action along an equivariant quotient. -/

@[expose] public noncomputable section
namespace BGT.Factors
open Subgroup LinearLength

variable {G U V : Type} [Group G] [Group U] [Group V]

theorem descend (a : G →* MulAut U) (t : U →* V) (sur : Function.Surjective t)
    (stable : ∀ g : G, ∀ x ∈ t.ker, a g x ∈ t.ker) :
    ∃ b : G →* MulAut V, ∀ (g : G) (x : U), b g (t x) = t (a g x) := by
  let f (g : G) : V →* V := t.liftOfSurjective sur
    ⟨t.comp (a g).toMonoidHom,stable g⟩
  have act (g : G) (x : U) : f g (t x) = t (a g x) :=
    t.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sur)
      ⟨t.comp (a g).toMonoidHom,stable g⟩ x
  have unit (y : V) : f 1 y = y := by
    obtain ⟨x,rfl⟩ := sur y
    rw [act,map_one]
    rfl
  have mul (g h : G) (y : V) : f (g*h) y = f g (f h y) := by
    obtain ⟨x,rfl⟩ := sur y
    rw [act,act,act,map_mul]
    rfl
  let b (g : G) : MulAut V :=
    { toFun := f g
      invFun := f g⁻¹
      left_inv := fun y => by rw [← mul,inv_mul_cancel,unit]
      right_inv := fun y => by rw [← mul,mul_inv_cancel,unit]
      map_mul' := (f g).map_mul }
  exact ⟨⟨⟨b,MulEquiv.ext unit⟩,fun g h => MulEquiv.ext (mul g h)⟩,act⟩

variable {P : Subgroup G} [P.Normal] {t : P →* V} {b : G →* MulAut V}

theorem inner (sur : Function.Surjective t)
    (lift : ∀ (g : G) (x : P), b g (t x) = t (conjugation P g x))
    (p : P) : b p.val = MulAut.conj (t p) := by
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := sur y
  rw [lift]
  change t (p*x*p⁻¹) = t p*t x*(t p)⁻¹
  rw [map_mul,map_mul,map_inv]

theorem inner_mem (sur : Function.Surjective t)
    (lift : ∀ (g : G) (x : P), b g (t x) = t (conjugation P g x))
    (v : V) : MulAut.conj v ∈ b.range := by
  obtain ⟨p,rfl⟩ := sur v
  exact ⟨p.val,inner sur lift p⟩

end BGT.Factors
