module
public import GrowthGap.SolvableProjective

/-! The irreducible bound in the central case, using the class-two
preimage. The small projective ranks are handled by counting matrices. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open Subgroup Module Classical

variable {G F K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  [Finite G] [Group.IsSolvable G] [FiniteDimensional K V] [IsAlgClosed K]
  {ρ : Representation K G V}

theorem SimpleSpace.projective [Nontrivial V] [Group F] [Finite F]
    (u : SimpleSpace ρ) (faith : Function.Injective ρ) (sm : Smaller (finrank K V))
    (c : CentralAbelian G) (q : G →* F) (eq : q.ker = center G)
    (sur : Function.Surjective q) (E : Subgroup F) [E.Normal]
    [Nontrivial E] [IsMulCommutative E] {p : ℕ} (hp : p.Prime) (ex : ∀ x : E, x^p = 1) :
    Subgroup.derivedSeries G (cost (finrank K V) - 2) ≤ ρ.ker := by
  let N := E.comap q
  let τ := ρ.comp N.subtype
  have two : ClassTwo N := projective_class eq E
  obtain ⟨z⟩ := u.centerActs (N := N) faith c
  obtain ⟨A,ab,max⟩ := maximal_abelian N
  have inc : center N ≤ A := (center_le_centralizer _).trans max
  let : A.Normal := two.normal inc
  obtain ⟨χ,ne⟩ := weight_exists (τ.comp A.subtype)
  let W := weight (τ.comp A.subtype) χ
  have pos : 0 < finrank K W := Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr ne)
  have size : A.index * finrank K W ≤ finrank K V := by
    have le := z.inertia_le two max ne
    have idx := Nat.le_of_dvd (Nat.pos_of_ne_zero (inertia A χ).index_ne_zero_of_finite)
      (index_dvd_of_le le)
    exact (Nat.mul_le_mul_right _ idx).trans (orbit_size τ χ)
  have sq : Nat.card E ≤ A.index^2 := by
    rw [← projective_center c eq sur]
    exact two.bound inc z.z z.inj
  have big : 1 < Nat.card E := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have h : 2 ≤ A.index := by
    by_contra! h
    have b := sq.trans (Nat.pow_le_pow_left (show A.index ≤ 1 by omega) 2)
    omega
  have lt := (lt_mul_of_one_lt_left pos h).trans_le size
  obtain ⟨r,rp,sz,auto,act⟩ := elementary_action hp ex big
  let f := (conjugation E).comp q
  have step : ∃ i, Subgroup.derivedSeries G i ≤ f.ker ∧ i+1+cost (finrank K W)+2 ≤ cost (finrank K V) := by
    rcases le_or_gt (2*r) A.index with large|small
    · have a := (Nat.le_mul_of_pos_right A.index pos).trans size
      exact ⟨cost r,act sm (by omega) f,log_space pos size large rp⟩
    have b : Nat.card f.range ≤ Nat.card (MulAut E) :=
      Nat.card_le_card_of_injective f.range.subtype f.range.subtype_injective
    have low := (Nat.pow_le_pow_left hp.two_le r).trans sz.ge
    exact ⟨56,finite_image f (b.trans (auto.trans (small_action low sq small))),
      narrow_space pos size h⟩
  obtain ⟨i,le,bd⟩ := step
  have next : Subgroup.derivedSeries G (i+1) ≤ centralizer (N : Set G) :=
    (commutator_mono le le).trans (projective_comm eq E)
  exact u.kill sm (centralizer_stable ρ χ) ne lt next bd

theorem irreducible (u : SimpleSpace ρ) (faith : Function.Injective ρ)
    (sm : Smaller (finrank K V)) :
    Subgroup.derivedSeries G (cost (finrank K V) - 2) ≤ ρ.ker := by
  cases subsingleton_or_nontrivial V with
  | inl t => exact fun _ _ => ker_iff.mpr (fun _ => Subsingleton.elim _ _)
  | inr t =>
    by_cases c : CentralAbelian G
    case neg =>
      unfold CentralAbelian at c
      push Not at c
      obtain ⟨E,_,_,out⟩ := c
      exact u.abelian faith sm out
    by_cases centerAll : center G = ⊤
    · apply (Subgroup.derivedSeries_antitone G
        (by unfold cost; omega : 0+1 ≤ cost (finrank K V)-2)).trans
      apply commutator_le.mpr
      intro x _ y _
      rw [commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp
        (show y ∈ center G by rw [centerAll]; trivial) x)]
      exact ρ.ker.one_mem
    let : Nontrivial (G ⧸ center G) := QuotientGroup.nontrivial_iff.mpr centerAll
    obtain ⟨p,E,hp,_,_,_,ex⟩ := elementary_normal (G ⧸ center G)
    exact u.projective faith sm c (QuotientGroup.mk' _) (QuotientGroup.ker_mk' _)
      (QuotientGroup.mk'_surjective _) E hp ex

end BGT.LinearLength
