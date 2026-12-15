module
public import GrowthGap.SolvableFlag
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness

/-! A nontrivial soluble group of finite order has a nonzero normal
elementary abelian subgroup. We use its action, and also the action
on the individual orbits of this subgroup. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open scoped IsMulCommutative
open scoped commutatorElement
open Subgroup Module Classical

variable {G E : Type} [Group G] {p : ℕ}

theorem last_abelian (G : Type) [Group G] [Group.IsSolvable G] [Nontrivial G] :
    ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧
      ∀ x ∈ H, ∀ y ∈ H, x*y = y*x := by
  have ex := Group.IsSolvable.solvable (G := G)
  have last : ∃ k, Nat.find ex = k+1 := Nat.exists_eq_succ_of_ne_zero (by
    intro e
    have t := Nat.find_spec ex
    rw [e,Subgroup.derivedSeries_zero] at t
    exact top_ne_bot t)
  obtain ⟨k,hk⟩ := last
  have a : Subgroup.derivedSeries G k ≠ ⊥ := Nat.find_min ex (by omega)
  have b := Nat.find_spec ex
  rw [hk,Subgroup.derivedSeries_succ] at b
  refine ⟨_,Subgroup.derivedSeries_normal G k,a,?_⟩
  intro x hx y hy
  exact commutatorElement_eq_one_iff_mul_comm.mp
    (show ⁅x,y⁆ ∈ (⊥ : Subgroup G) by rw [← b]; exact commutator_mem_commutator hx hy)

theorem elementary_normal (G : Type) [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G] :
    ∃ (p : ℕ) (E : Subgroup G), p.Prime ∧ E.Normal ∧ Nontrivial E ∧
      IsMulCommutative E ∧ ∀ x : E, x^p = 1 := by
  obtain ⟨H,n,ne,c⟩ := last_abelian G
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd ((one_lt_card_iff_ne_bot _).mpr ne).ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' p dv
  let A : Subgroup G :=
    { carrier := {x | x ∈ H ∧ x^p = 1}
      one_mem' := ⟨H.one_mem,one_pow _⟩
      mul_mem' := fun {x y} a b => ⟨H.mul_mem a.1 b.1,by
        rw [(show Commute x y from c x a.1 y b.1).mul_pow,a.2,b.2,one_mul]⟩
      inv_mem' := fun {x} a => ⟨H.inv_mem a.1,by rw [inv_pow,a.2,inv_one]⟩ }
  refine ⟨p,A,hp,⟨?_⟩,?_,⟨⟨?_⟩⟩,?_⟩
  · intro x hx g
    refine ⟨n.conj_mem _ hx.1 g,?_⟩
    change (MulAut.conj g x)^p = 1
    rw [← map_pow,hx.2,map_one]
  · have m : u.val ∈ A := ⟨u.property,by rw [← hu,← coe_pow,pow_orderOf_eq_one,coe_one]⟩
    have nz : u ≠ 1 := by rintro rfl; rw [orderOf_one] at hu; exact hp.ne_one hu.symm
    exact ⟨⟨⟨u.val,m⟩,1,fun e => nz (Subtype.ext (congrArg (fun x : A => x.val) e))⟩⟩
  · intro x y
    exact Subtype.ext (c _ x.property.1 _ y.property.1)
  exact fun x => Subtype.ext x.property.2

section Linear
variable [CommGroup E] [Finite E] [Fact p.Prime] [Module (ZMod p) (Additive E)]

def autoLinear (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive E)] (e : MulAut E) :
    End (ZMod p) (Additive E) :=
  (MulEquiv.toAdditive e).toAddMonoidHom.toZModLinearMap p

omit [Finite E] in
theorem auto_injective : Function.Injective (autoLinear (E := E) p) := by
  intro a b eq
  apply MulEquiv.ext
  intro x
  exact congrArg (fun f : End (ZMod p) (Additive E) => (f (Additive.ofMul x)).toMul) eq

def autoRep (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive E)] (f : G →* MulAut E) :
    Representation (ZMod p) G (Additive E) where
  toFun g := autoLinear p (f g)
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

theorem auto_size : Nat.card (MulAut E) ≤ Nat.card E ^ finrank (ZMod p) (Additive E) := by
  let : Module.Finite (ZMod p) (Additive E) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (Additive E)
  let F := fun a : MulAut E => fun i => (autoLinear p a (b i)).toMul
  have inj : Function.Injective F := by
    intro x y eq
    apply auto_injective (p := p)
    apply b.ext
    intro i
    exact congrArg Additive.ofMul (congrFun eq i)
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective F inj

end Linear

private theorem elementary_action_mod {E : Type} [CommGroup E] [Finite E]
    [Fact p.Prime] [Module (ZMod p) (Additive E)] (big : 1 < Nat.card E) :
    ∃ r : ℕ, 0 < r ∧ Nat.card E = p^r ∧ Nat.card (MulAut E) ≤ Nat.card E ^ r ∧
      ∀ {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {n : ℕ},
        Smaller n → r < n → ∀ f : H →* MulAut E, Subgroup.derivedSeries H (cost r) ≤ f.ker := by
  have : Module.Finite (ZMod p) (Additive E) := Module.Finite.of_finite
  let r := finrank (ZMod p) (Additive E)
  have size : Nat.card E = p^r := by
    have e := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive E)
    rw [Nat.card_congr (Additive.ofMul : E ≃ Additive E),e,Nat.card_eq_fintype_card,ZMod.card]
  have pos : 0 < r := Nat.pos_of_ne_zero (fun e => by rw [size,e,pow_zero] at big; omega)
  refine ⟨r,pos,size,auto_size (p := p),?_⟩
  intro H _ _ _ n h lt f g hg
  have b : Subgroup.derivedSeries H (cost r) ≤ (autoRep p f).ker :=
    h (autoRep p f) lt
  have t := b hg
  exact auto_injective (p := p) (show autoLinear p (f g) = autoLinear p (1 : MulAut E) from t)

theorem elementary_action {E : Type} [Group E] [Finite E] [IsMulCommutative E]
    (hp : p.Prime) (exp : ∀ x : E, x^p = 1) (big : 1 < Nat.card E) :
    ∃ r : ℕ, 0 < r ∧ Nat.card E = p^r ∧ Nat.card (MulAut E) ≤ Nat.card E ^ r ∧
      ∀ {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {n : ℕ},
        Smaller n → r < n → ∀ f : H →* MulAut E, Subgroup.derivedSeries H (cost r) ≤ f.ker := by
  have : Fact p.Prime := ⟨hp⟩
  let m : Module (ZMod p) (Additive E) := AddCommGroup.zmodModule
    (n := p) (G := Additive E)
    (fun x => Additive.toMul.injective (by simpa [toMul_nsmul] using exp x.toMul))
  exact @elementary_action_mod p E IsMulCommutative.instCommGroup _ _ m big

end BGT.LinearLength
