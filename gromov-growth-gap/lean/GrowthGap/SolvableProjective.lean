module
public import GrowthGap.SolvableScalar

/-! Lift an elementary abelian normal subgroup modulo the center.
The projective kernel acts by central twists, so one further derived
step centralizes the whole preimage. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open scoped commutatorElement
open Subgroup Module Classical

variable {G F : Type} [Group G] [Group F] {q : G →* F} {E : Subgroup F}

theorem projective_center (c : CentralAbelian G) (eq : q.ker = center G)
    (sur : Function.Surjective q) (E : Subgroup F) [E.Normal] :
    (center (E.comap q)).index = Nat.card E := by
  let N := E.comap q
  let f : N →* E := (q.comp N.subtype).codRestrict E (fun x => x.property)
  have fs : Function.Surjective f := by
    intro x
    obtain ⟨a,ha⟩ := sur x.val
    exact ⟨⟨a,show q a ∈ E from ha.symm ▸ x.property⟩,Subtype.ext ha⟩
  have k : center N = f.ker := by
    ext x
    constructor
    · intro hx
      have m := c.center_le hx
      rw [← eq] at m
      exact Subtype.ext (show q x.val = 1 from m)
    intro hx
    have m : x.val ∈ q.ker := congrArg (fun y : E => y.val) (MonoidHom.mem_ker.mp hx)
    rw [eq] at m
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp m y.val)
  rw [k,index_ker,MonoidHom.range_eq_top.mpr fs]
  simp

theorem projective_class (eq : q.ker = center G) (E : Subgroup F)
    [IsMulCommutative E] : ClassTwo (E.comap q) := by
  intro a b
  have m : ⁅a.val,b.val⁆ ∈ center G := by
    rw [← eq,MonoidHom.mem_ker,map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (commute_in (show q a.val ∈ E from a.property) (show q b.val ∈ E from b.property))
  exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp m y.val)

theorem projective_comm (eq : q.ker = center G) (E : Subgroup F) [E.Normal] :
    let T := ((conjugation E).comp q).ker
    ⁅T,T⁆ ≤ centralizer (E.comap q : Set G) := by
  intro T
  have twist {a : G} (ha : a ∈ T) {x : G} (hx : x ∈ E.comap q) : ⁅a,x⁆ ∈ center G := by
    rw [← eq,MonoidHom.mem_ker,map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (centralize (E := E) (x := q a) ha hx)
  apply commutator_le.mpr
  intro a ha b hb x hx
  have f := twist (T.inv_mem ha) hx
  have j := twist (T.inv_mem hb) hx
  have rev : a⁻¹*b⁻¹*x*(a⁻¹*b⁻¹)⁻¹ = b⁻¹*a⁻¹*x*(b⁻¹*a⁻¹)⁻¹ := by
    calc
      _ = a⁻¹ * ⁅b⁻¹,x⁆ * x * (a⁻¹)⁻¹ := by rw [commutatorElement_def]; group
      _ = ⁅b⁻¹,x⁆ * ⁅a⁻¹,x⁆ * x := by
        rw [mem_center_iff.mp j a⁻¹,commutatorElement_def a⁻¹]; group
      _ = ⁅a⁻¹,x⁆ * ⁅b⁻¹,x⁆ * x := by rw [mem_center_iff.mp f ⁅b⁻¹,x⁆]
      _ = b⁻¹ * ⁅a⁻¹,x⁆ * x * (b⁻¹)⁻¹ := by
        rw [mem_center_iff.mp f b⁻¹,commutatorElement_def b⁻¹]; group
      _ = _ := by rw [commutatorElement_def]; group
  calc
    _ = a*b * (b⁻¹*a⁻¹*x*(b⁻¹*a⁻¹)⁻¹) * (a⁻¹*b⁻¹) := by rw [commutatorElement_def]; group
    _ = _ := by rw [← rev,commutatorElement_def]; group

end BGT.LinearLength
