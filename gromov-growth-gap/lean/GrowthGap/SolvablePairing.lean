module
public import GrowthGap.SolvableAbelian

/-! A class-two index estimate by independence of multiplicative
characters. No structure theorem for finite primitive linear groups
is needed. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open scoped commutatorElement
open Subgroup Module Classical

variable {F K : Type} [Group F] [Field K] {A : Subgroup F}

def ClassTwo (F : Type) [Group F] := ∀ a b : F, ⁅a,b⁆ ∈ center F

def ClassTwo.pair (c : ClassTwo F) (a : F) : F →* center F where
  toFun x := ⟨⁅a,x⁆,c _ _⟩
  map_one' := Subtype.ext (by change ⁅a,(1:F)⁆ = 1; simp [commutatorElement_def])
  map_mul' x y := by
    apply Subtype.ext
    change ⁅a,x*y⁆ = ⁅a,x⁆ * ⁅a,y⁆
    calc
      _ = ⁅a,x⁆ * (x * ⁅a,y⁆ * x⁻¹) := by simp only [commutatorElement_def]; group
      _ = _ := by rw [mem_center_iff.mp (c a y) x,mul_inv_cancel_right]

theorem ClassTwo.normal (c : ClassTwo F) (inc : center F ≤ A) : A.Normal := by
  constructor
  intro x hx g
  have t := A.mul_mem (inc (c g x)) hx
  simpa only [commutatorElement_def,inv_mul_cancel_right] using t

theorem ClassTwo.bound [Finite F] (c : ClassTwo F) (inc : center F ≤ A)
    [IsMulCommutative A] (z : center F →* K) (inj : Function.Injective z) :
    (center F).index ≤ A.index^2 := by
  have := c.normal inc
  let L := (center F).subgroupOf A
  let T := A ⧸ L
  let : Fintype T := Fintype.ofFinite T
  let := Fintype.ofFinite (F ⧸ A)
  choose r hr using (QuotientGroup.mk_surjective (s := L))
  have sub (a : A) : A ≤ (z.comp (c.pair a.val)).ker := by
    intro x hx
    have e : c.pair a.val x = 1 := Subtype.ext
      (commutatorElement_eq_one_iff_mul_comm.mpr (commute_in a.property hx))
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,e,map_one]
  let f : T → (F ⧸ A →* K) :=
    fun t => QuotientGroup.lift A _ (sub (r t))
  have fi : Function.Injective f := by
    intro u v eq
    have ma (x : F) : ⁅(r u).val,x⁆ = ⁅(r v).val,x⁆ := by
      have t := DFunLike.congr_fun eq (QuotientGroup.mk (s := A) x)
      exact congrArg Subtype.val (inj (show z (c.pair (r u).val x) =
        z (c.pair (r v).val x) from t))
    have same : QuotientGroup.mk (s := L) (r u) = QuotientGroup.mk (r v) := by
      apply QuotientGroup.eq.mpr
      change (r u).val⁻¹ * (r v).val ∈ center F
      apply mem_center_iff.mpr
      intro x
      calc
        x * ((r u).val⁻¹ * (r v).val) =
            (r u).val⁻¹ * ⁅(r u).val,x⁆ * x * (r v).val := by
              simp only [commutatorElement_def]; group
        _ = _ := by rw [ma]; simp only [commutatorElement_def]; group
    exact (hr u).symm.trans (same.trans (hr v))
  have d := ((linearIndependent_monoidHom (F ⧸ A) K).comp f fi).fintype_card_le_finrank
  rw [finrank_pi] at d
  have a : (center F).relIndex A ≤ A.index := by
    change Nat.card T ≤ Nat.card (F ⧸ A)
    rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  rw [← relIndex_mul_index inc,sq]
  exact Nat.mul_le_mul_right _ a

end BGT.LinearLength
