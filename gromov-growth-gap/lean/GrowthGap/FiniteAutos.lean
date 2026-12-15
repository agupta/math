module
public import GrowthGap.FiniteOpposite

/-! Order bounds from a short list of generators and a transitive
normal subgroup. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Gap LinearLength Classical

variable {G : Type} [Group G] [Finite G] {n l : ℕ} {E H : Subgroup G}

theorem generators (cap : Nat.card G ≤ 2^l) :
    ∃ T : Finset G, gen T = ⊤ ∧ T.card ≤ l := by
  by_contra! no
  have build (j : ℕ) (le : j ≤ l) : ∃ T : Finset G, T.card ≤ j ∧ 2^j ≤ Nat.card (gen T) := by
    induction j with
    | zero => exact ⟨∅,by simp,by rw [pow_zero]; exact Nat.card_pos⟩
    | succ j ih =>
      obtain ⟨T,lt,size⟩ := ih (by omega)
      have ne : gen T ≠ ⊤ := fun e => (no T e).not_ge (by omega)
      obtain ⟨x,_,out⟩ := Set.not_subset.mp
        (show ¬(⊤ : Subgroup G) ≤ gen T from fun t => ne (top_unique t))
      have grow : gen T < gen (insert x T) :=
        (gen_mono (subset_insert _ _)).lt_of_ne (fun h => out (h.symm ▸ letter (mem_insert_self _ _)))
      refine ⟨insert x T,(card_insert_le _ _).trans (Nat.succ_le_succ lt),?_⟩
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ size).trans (double_of_lt grow)
  obtain ⟨T,h,size⟩ := build l le_rfl
  have ne : gen T ≠ ⊤ := fun e => (no T e).not_ge h
  have bound := double_of_lt (lt_top_iff_ne_top.mpr ne)
  rw [Subgroup.card_top] at bound
  have pos : 0 < Nat.card G := Nat.card_pos
  omega

theorem autos (cap : Nat.card G ≤ 2^l) : Nat.card (MulAut G) ≤ 2^(l*l) := by
  obtain ⟨T,t,le⟩ := generators cap
  let f : MulAut G → ↥T → G := fun a x => a x.val
  have inj : Function.Injective f := by
    intro a b eq
    have e : a.toMonoidHom = b.toMonoidHom :=
      MonoidHom.eq_of_eqOn_dense t (fun x hx => congrFun eq (⟨x,hx⟩ : T))
    exact MulEquiv.ext (fun x => DFunLike.congr_fun e x)
  apply le_trans (Nat.card_le_card_of_injective f inj)
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := ↥T),Fintype.card_coe,pow_mul]
  exact (Nat.pow_le_pow_left cap _).trans (Nat.pow_le_pow_right (by positivity) le)

theorem autos_card (G : Type) [Group G] [Finite G] :
    Nat.card (MulAut G) ≤ Nat.card G ^ Nat.card G := by
  have inj : Function.Injective (fun a : MulAut G => (a : G → G)) :=
    fun _ _ e => MulEquiv.ext (congrFun e)
  simpa only [Nat.card_fun] using Nat.card_le_card_of_injective _ inj

theorem transitive_size [E.Normal] (all : E ⊔ H = ⊤)
    (core : H.normalCore = ⊥) : Nat.card G ≤ H.index * Nat.card (MulAut E) := by
  let f : G → (G ⧸ H) × MulAut E := fun g => (QuotientGroup.mk g,conjugation E g)
  have inj : Function.Injective f := by
    intro x y he
    have k : x⁻¹*y ∈ (conjugation E).ker :=
      ((conjugation E).eq_iff).mp (congrArg Prod.snd he).symm
    have h : x⁻¹*y ∈ H := QuotientGroup.eq.mp (congrArg Prod.fst he)
    have mem : x⁻¹*y ∈ H.normalCore := by
      intro g
      obtain ⟨z,hz,e,he',rfl⟩ := mem_sup_of_normal_right.mp
        (show g ∈ H ⊔ E by rw [sup_comm,all]; trivial)
      rw [mul_inv_rev,show z*e*(x⁻¹*y)*(e⁻¹*z⁻¹) = z*(e*(x⁻¹*y)*e⁻¹)*z⁻¹ by group,
        ← centralize k he',mul_inv_cancel_right]
      exact H.mul_mem (H.mul_mem hz h) (H.inv_mem hz)
    exact inv_mul_eq_one.mp (mem_bot.mp (core ▸ mem))
  rw [index_eq_card,← Nat.card_prod]
  exact Nat.card_le_card_of_injective f inj

theorem index_two (n : H ≠ ⊤) : 2 ≤ H.index := by
  have p : 0 < H.index := by rw [index_eq_card]; exact Nat.card_pos
  have t : H.index ≠ 1 := fun e => n (index_eq_one.mp e)
  omega

end BGT.Diameter
