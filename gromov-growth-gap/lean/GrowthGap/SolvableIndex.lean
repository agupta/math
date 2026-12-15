module
public import GrowthGap.SolvableElementary

/-! A primitive section of a transitive action. Factor out the core of
a maximal subgroup and keep the original index. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open Subgroup Module Classical

variable {G F : Type} [Group G] [Group F] {H J : Subgroup G} {n : ℕ}

theorem next_overgroup [Finite G] (ne : H ≠ ⊤) :
    ∃ J : Subgroup G, H < J ∧ IsCoatom (H.subgroupOf J) := by
  have ex : ∃ n : ℕ, ∃ J : Subgroup G, H < J ∧ Nat.card J = n :=
    ⟨_,⊤,lt_top_iff_ne_top.mpr ne,rfl⟩
  obtain ⟨J,lt,sz⟩ := Nat.find_spec ex
  refine ⟨J,lt,fun e => lt.not_ge (subgroupOf_eq_top.mp e),?_⟩
  intro T a
  let L := T.map J.subtype
  have b : H < L := by
    have e := map_subgroupOf_eq_of_le lt.le
    exact lt_of_le_of_ne (e.ge.trans (map_mono a.le))
      (fun z => a.ne (map_injective J.subtype_injective (e.trans z)))
  have l : L ≤ J := map_subtype_le _
  by_contra ht
  have proper : L < J := l.lt_of_ne (by
    intro eq
    apply ht
    apply map_injective J.subtype_injective
    rw [← MonoidHom.range_eq_map,range_subtype]
    exact eq)
  have low := Nat.find_min' ex ⟨_,b,rfl⟩
  have high := double_of_lt proper
  have pos : 0 < Nat.card L := Nat.card_pos
  omega

theorem primitive_quotient (h : IsCoatom H) :
    ∃ (F : Type) (_ : Group F) (q : G →* F) (K : Subgroup F),
      Function.Surjective q ∧ H = K.comap q ∧ H.index = K.index ∧
        IsCoatom K ∧ K.normalCore = ⊥ := by
  let q := QuotientGroup.mk' H.normalCore
  let K := H.map q
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have sub : q.ker ≤ H := by unfold q; rw [QuotientGroup.ker_mk']; exact normalCore_le _
  have e : K.comap q = H := comap_map_eq_self sub
  refine ⟨_,_,q,K,sur,e.symm,(congrArg Subgroup.index e.symm).trans
    (K.index_comap_of_surjective sur),?_,?_⟩
  · have ne : K ≠ ⊤ := by
      intro eq
      apply h.1
      rw [← e,eq,comap_top]
    refine ⟨ne,?_⟩
    intro T ht
    have lt : H < T.comap q := by
      apply e.symm.trans_lt
      exact lt_of_le_of_ne (comap_mono ht.le)
        (fun z => ht.ne (comap_injective sur z))
    apply comap_injective sur
    rw [h.2 _ lt,comap_top]
  · have le : K.normalCore.comap q ≤ H.normalCore := normal_le_normalCore.mpr
      ((comap_mono K.normalCore_le).trans e.le)
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨x,rfl⟩ := sur y
    have m : x ∈ H.normalCore := le hy
    exact (QuotientGroup.eq_one_iff _).mpr m

theorem Smaller.index (s : Smaller n) [Finite G] [Group.IsSolvable G]
    (H : Subgroup G) (lt : H.index < n) :
    Subgroup.derivedSeries G (cost H.index) ≤ H := by
  let := Fintype.ofFinite (G ⧸ H)
  let ρ := Representation.ofMulAction ℚ G (G ⧸ H)
  have e : finrank ℚ (MonoidAlgebra ℚ (G ⧸ H)) = H.index := by
    rw [(MonoidAlgebra.coeffLinearEquiv ℚ : MonoidAlgebra ℚ (G ⧸ H) ≃ₗ[ℚ] ((G ⧸ H) →₀ ℚ)).finrank_eq,
      finrank_finsupp,finrank_self,mul_one,index_eq_card,Nat.card_eq_fintype_card]
  have b := s ρ (e.trans_lt lt)
  rw [e] at b
  intro x hx
  let o := QuotientGroup.mk (s := H) 1
  have eq := ker_iff.mp (b hx) (MonoidAlgebra.single o 1)
  rw [show ρ = Representation.ofMulAction ℚ G (G ⧸ H) from rfl,
    Representation.ofMulAction_single] at eq
  have t : x • o = o := by
    by_contra ne
    have h := congrArg (fun f => MonoidAlgebra.coeff f o) eq
    simp [MonoidAlgebra.coeff_single, ne] at h
  have u := QuotientGroup.eq.mp (show QuotientGroup.mk (s := H) 1 =
    QuotientGroup.mk (s := H) (x*1) from t.symm)
  simpa using u

end BGT.LinearLength
