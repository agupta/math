module
public import GrowthGap.SolvableIndex

/-! A nontrivial abelian normal subgroup in a faithful primitive
permutation group acts regularly. The kernel of its automorphism action
has commutator subgroup in the point stabilizer. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open scoped commutatorElement
open Subgroup Module Classical

variable {G : Type} [Group G] {E H : Subgroup G} {n : ℕ}

def conjugation (E : Subgroup G) [E.Normal] : G →* MulAut E :=
  E.normalizerMonoidHom.comp
    (MonoidHom.codRestrict (MonoidHom.id G) (Subgroup.normalizer E) (fun _ => by
      rw [normalizer_eq_top]; trivial))

theorem conjugation_apply (E : Subgroup G) [E.Normal] (g : G) (x : E) :
    (conjugation E g x).val = g*x.val*g⁻¹ := rfl

theorem centralize [E.Normal] {x : G} (h : x ∈ (conjugation E).ker) {e : G} (m : e ∈ E) :
    x*e = e*x := by
  have t := congrArg Subtype.val
    (DFunLike.congr_fun (MonoidHom.mem_ker.mp h) (⟨e,m⟩ : E))
  change x*e*x⁻¹ = e at t
  exact mul_inv_eq_iff_eq_mul.mp t

theorem commute_in [IsMulCommutative E] {x y : G} (hx : x ∈ E) (hy : y ∈ E) :
    x*y = y*x := by
  exact congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨x,hx⟩ : E) ⟨y,hy⟩)

theorem regular [E.Normal] [IsMulCommutative E] (all : E ⊔ H = ⊤)
    (core : H.normalCore = ⊥) : E ⊓ H ≤ ⊥ := by
  have : (E ⊓ H).Normal := by
    constructor
    intro x hx g
    obtain ⟨e,he,h,hh,rfl⟩ := mem_sup_of_normal_left.mp
      (show g ∈ E ⊔ H by rw [all]; trivial)
    have m := Subgroup.Normal.conj_mem (H := E) _ hx.1 h
    rw [mul_inv_rev,show e*h*x*(h⁻¹*e⁻¹) = e*(h*x*h⁻¹)*e⁻¹ by group,
      commute_in he m,mul_inv_cancel_right]
    exact ⟨m,H.mul_mem (H.mul_mem hh hx.2) (H.inv_mem hh)⟩
  exact (normal_le_normalCore.mpr inf_le_right).trans core.le

theorem regular_size [Finite G] [E.Normal] [IsMulCommutative E] (all : E ⊔ H = ⊤)
    (core : H.normalCore = ⊥) : Nat.card E ≤ H.index := by
  rw [index_eq_card]
  apply Nat.card_le_card_of_injective (fun x : E => QuotientGroup.mk (s := H) x.val)
  intro x y e
  have m : x.val⁻¹*y.val ∈ E := E.mul_mem (E.inv_mem x.property) y.property
  have z : x.val⁻¹*y.val = 1 := regular all core ⟨m,QuotientGroup.eq.mp e⟩
  exact Subtype.ext (inv_mul_eq_one.mp z)

theorem regular_comm [E.Normal] [IsMulCommutative E] (all : E ⊔ H = ⊤) :
    ⁅(conjugation E).ker,(conjugation E).ker⁆ ≤ H := by
  have pick (x : G) : ∃ t ∈ E, ∃ h ∈ H, t*h = x :=
    mem_sup_of_normal_left.mp (by rw [all]; trivial)
  apply commutator_le.mpr
  intro x hx y hy
  obtain ⟨u,hu,a,ha,ea⟩ := pick x⁻¹
  obtain ⟨v,hv,b,hb,eb⟩ := pick y⁻¹
  have d : x⁻¹*y⁻¹ = u*v*(a*b) := by
    calc
      _ = x⁻¹*(v*b) := by rw [eb]
      _ = v*x⁻¹*b := by rw [← mul_assoc,centralize ((conjugation E).ker.inv_mem hx) hv]
      _ = _ := by rw [← ea,← mul_assoc v,commute_in hv hu,mul_assoc]
  have e : y⁻¹*x⁻¹ = u*v*(b*a) := by
    calc
      _ = y⁻¹*(u*a) := by rw [ea]
      _ = u*y⁻¹*a := by rw [← mul_assoc,centralize ((conjugation E).ker.inv_mem hy) hu]
      _ = _ := by rw [← eb]; simp only [mul_assoc]
  rw [show ⁅x,y⁆ = (y⁻¹*x⁻¹)⁻¹*(x⁻¹*y⁻¹) by rw [commutatorElement_def]; group,
    d,e,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact H.mul_mem (H.inv_mem (H.mul_mem hb ha)) (H.mul_mem ha hb)

end BGT.LinearLength
