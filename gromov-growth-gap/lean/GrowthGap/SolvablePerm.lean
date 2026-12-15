module
public import GrowthGap.SolvableAffine

/-! A logarithmic bound for reaching a stabilizer. Use the permutation
representation on a coarser partition, then a smaller linear action on
one elementary abelian group. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open Subgroup Module Classical

variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G] {H : Subgroup G} {n d : ℕ}

theorem primitive_step (max : IsCoatom H) (core : H.normalCore = ⊥) :
    ∃ r : ℕ, 0 < r ∧ 2^r ≤ H.index ∧ ∀ {n}, Smaller n → r < n →
      Subgroup.derivedSeries G (cost r + 1) ≤ H := by
  have : Nontrivial G := by
    by_contra! h
    exact max.1 (Subsingleton.elim _ _)
  obtain ⟨p,E,hp,n,nt,ab,ex⟩ := elementary_normal G
  have ne := E.nontrivial_iff_ne_bot.mp nt
  have all : E ⊔ H = ⊤ := by
    apply max.2
    exact le_sup_right.lt_of_not_ge (fun le => ne (le_bot_iff.mp
      ((normal_le_normalCore.mpr (le_sup_left.trans le)).trans core.le)))
  have big := (one_lt_card_iff_ne_bot E).mpr ne
  obtain ⟨r,hr,sz,_,act⟩ := elementary_action hp ex big
  refine ⟨r,hr,(Nat.pow_le_pow_left hp.two_le r).trans
    (sz.ge.trans (regular_size all core)),?_⟩
  intro m sm lt
  have l := act sm lt (conjugation E)
  exact (commutator_mono l l).trans (regular_comm all)

theorem maximal_step (max : IsCoatom H) :
    ∃ r : ℕ, 0 < r ∧ 2^r ≤ H.index ∧ ∀ {n}, Smaller n → r < n →
      Subgroup.derivedSeries G (cost r + 1) ≤ H := by
  obtain ⟨F,group,q,K,sur,e,size,co,core⟩ := primitive_quotient max
  let : Finite F := Finite.of_surjective q sur
  let : Group.IsSolvable F := Group.isSolvable_of_surjective sur
  obtain ⟨r,hr,sz,h⟩ := primitive_step co core
  refine ⟨r,hr,sz.trans_eq size.symm,?_⟩
  intro n sm lt x hx
  rw [e]
  exact h sm lt (Subgroup.map_derivedSeries_le_derivedSeries q _ (mem_map_of_mem q hx))

theorem Smaller.stabilizer (sm : Smaller n) (ne : H ≠ ⊤)
    (pos : 0 < d) (size : H.index*d ≤ n) :
    ∃ i, Subgroup.derivedSeries G i ≤ H ∧ i + cost d + 2 ≤ cost n := by
  obtain ⟨J,sub,max⟩ := next_overgroup ne
  obtain ⟨r,hr,sz,h⟩ := maximal_step max
  let b := J.index
  let t := (H.subgroupOf J).index
  have bp : 0 < b := Nat.pos_of_ne_zero J.index_ne_zero_of_finite
  have eq : b*t = H.index := (mul_comm _ _).trans (relIndex_mul_index sub.le)
  have bd : b*t*d ≤ n := by rw [eq]; exact size
  have big := (Nat.le_mul_of_pos_right (b*t) pos).trans bd
  have tp : 1 < t := one_lt_index_of_ne_top max.1
  have lb : b < n :=
    (lt_mul_of_one_lt_right bp tp).trans_le big
  have lr : r < n := by
    have e := (Nat.le_log_of_pow_le (by decide : 1 < 2) sz).trans_lt
      (Nat.log_lt_self 2 (show t ≠ 0 by omega))
    exact e.trans_le ((Nat.le_mul_of_pos_left _ bp).trans big)
  refine ⟨cost b + (cost r + 1),?_,?_⟩
  · have m := restrict_derived (sm.index J lb) (cost r+1)
    exact m.trans ((map_mono (h sm lr)).trans (map_subgroupOf_eq_of_le sub.le).le)
  rw [← Nat.add_assoc]
  exact orbit_cost bp hr pos sz bd

end BGT.LinearLength
