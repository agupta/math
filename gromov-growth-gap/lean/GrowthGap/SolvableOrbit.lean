module
public import GrowthGap.SolvableWeight

/-! The conjugates of a weight by coset representatives of its
stabilizer contribute independent subspaces of the same dimension. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open Subgroup Module Finset Classical

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  {E : Subgroup G} [E.Normal] {ρ : Representation K G V} {χ : E → K}

def inertia (E : Subgroup G) [E.Normal] (χ : E → K) : Subgroup G where
  carrier := {g | ∀ x : E, χ (conjugation E g x) = χ x}
  one_mem' := fun x => by rw [map_one,MulAut.one_apply]
  mul_mem' {a b} ha hb x := by rw [map_mul,MulAut.mul_apply,ha _,hb _]
  inv_mem' {a} h x := by
    have d := h (conjugation E a⁻¹ x)
    rwa [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply,eq_comm] at d

def conjugateWeight (χ : E → K) (g : G) : E → K :=
  fun x => χ (conjugation E g⁻¹ x)

omit [Field K] in
theorem weight_coset {a b : G} (h : conjugateWeight χ a = conjugateWeight χ b) :
    QuotientGroup.mk (s := inertia E χ) a = QuotientGroup.mk b := by
  apply QuotientGroup.eq.mpr
  intro x
  have t := congrFun h (conjugation E b x)
  simp only [conjugateWeight,← MulAut.mul_apply,← map_mul,inv_mul_cancel,
    map_one,MulAut.one_apply] at t
  exact t

theorem translate_weight {x : V} (hx : x ∈ weight (ρ.comp E.subtype) χ) (g : G) :
    ρ g x ∈ weight (ρ.comp E.subtype) (conjugateWeight χ g) := by
  apply weight_mem.mpr
  intro a
  let b := conjugation E g⁻¹ a
  have e : a.val*g = g*b.val := by rw [show b.val = _ from conjugation_apply E g⁻¹ a]; group
  have t : ρ b.val x = χ b • x := weight_mem.mp hx b
  change ρ a.val (ρ g x) = χ b • ρ g x
  rw [← mul_apply_eq_comp,← map_mul,e,map_mul,mul_apply_eq_comp,t,map_smul]

theorem inertia_stable (ρ : Representation K G V) (χ : E → K) :
    Stable (ρ.comp (inertia E χ).subtype) (weight (ρ.comp E.subtype) χ) := by
  intro g x hx
  have t := translate_weight hx g.val
  have e : conjugateWeight χ g.val = χ := funext ((inertia E χ).inv_mem g.property)
  rw [e] at t
  exact t

theorem orbit_size [IsMulCommutative E] [Finite G] [FiniteDimensional K V]
    (ρ : Representation K G V) (χ : E → K) :
    (inertia E χ).index * finrank K (weight (ρ.comp E.subtype) χ) ≤ finrank K V := by
  let J := inertia E χ
  let A := G ⧸ J
  let : Fintype A := Fintype.ofFinite A
  let W := weight (ρ.comp E.subtype) χ
  choose t ht using (QuotientGroup.mk_surjective (s := J))
  let a := fun i : A => conjugateWeight χ (t i)
  have ainj : Function.Injective a := fun i j e =>
    (ht i).symm.trans ((weight_coset e).trans (ht j))
  have ind := (weight_independent (ρ.comp E.subtype)).comp ainj
  let f : (A → W) →ₗ[K] V :=
    { toFun := fun u => ∑ i, ρ (t i) (u i).val
      map_add' := fun u v => by simp [sum_add_distrib]
      map_smul' := fun c u => by simp [smul_sum] }
  have inj : Function.Injective f := by
    intro u v e
    have t1 := (iSupIndep_iff_finsetSum_eq_imp_eq _).mp ind univ
      (fun i => ρ (t i) (u i).val) (fun i => ρ (t i) (v i).val)
      (fun i _ => ⟨translate_weight (u i).property _,translate_weight (v i).property _⟩) e
    funext i
    have d := congrArg (ρ (t i)⁻¹) (t1 i (mem_univ i))
    rw [Representation.inv_self_apply,Representation.inv_self_apply] at d
    exact Subtype.ext d
  have bound := LinearMap.finrank_le_finrank_of_injective (f := f) inj
  rw [finrank_pi_fintype,sum_const,card_univ,smul_eq_mul] at bound
  rw [index_eq_card,Nat.card_eq_fintype_card]
  exact bound

end BGT.LinearLength
