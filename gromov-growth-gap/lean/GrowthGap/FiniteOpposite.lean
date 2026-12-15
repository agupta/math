module
public import GrowthGap.FiniteCosets

/-! A two-sided product bound for subgroups missing every direct factor. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Classical

theorem telescope {α : Type} (L : Finset α) (f : Finset α → ℕ) (pos : ∀ I, 0 < f I)
    (step : ∀ a ∈ L, ∀ I J, I ⊆ L → J ⊆ L → a ∉ I → a ∉ J → Disjoint I J →
      2*f I*f J ≤ f (insert a I)*f (insert a J)) :
    2^L.card ≤ (f L)^2 := by
  have work (K I J : Finset α) (k : K ⊆ L) (i : I ⊆ L) (j : J ⊆ L)
      (ki : Disjoint K I) (kj : Disjoint K J) (ij : Disjoint I J) :
      2^K.card*f I*f J ≤ f (I ∪ K)*f (J ∪ K) := by
    induction K using Finset.induction_on generalizing I J with
    | empty => simp
    | @insert a K out ih =>
      obtain ⟨ai,h⟩ := disjoint_insert_left.mp ki
      obtain ⟨aj,l⟩ := disjoint_insert_left.mp kj
      obtain ⟨mem,sub⟩ := insert_subset_iff.mp k
      have u := step a mem I (J ∪ K) i (union_subset j sub) ai
        (fun e => (mem_union.mp e).elim aj out) (disjoint_union_right.mpr ⟨ij,h.symm⟩)
      have v := ih (insert a I) J sub (insert_subset_iff.mpr ⟨mem,i⟩) j
        (disjoint_insert_right.mpr ⟨out,h⟩) l (disjoint_insert_left.mpr ⟨aj,ij⟩)
      rw [card_insert_of_notMem out,pow_succ,union_insert,union_insert,← insert_union]
      apply le_of_mul_le_mul_right _ (Nat.mul_pos (pos (insert a I)) (pos (J ∪ K)))
      convert Nat.mul_le_mul u v using 1 <;> ring
  have e := work L ∅ ∅ (Finset.Subset.refl _) (empty_subset _) (empty_subset _)
    (disjoint_empty_right _) (disjoint_empty_right _) (disjoint_empty_left _)
  rw [empty_union,← sq] at e
  exact (Nat.le_mul_of_pos_right _ (pos _)).trans ((Nat.le_mul_of_pos_right _ (pos _)).trans e)

variable {G : Type} [Group G] [Finite G] {U A H : Subgroup G} {L : Finset (Subgroup G)}

theorem Packet.opposite (t : Packet U L) (miss : ∀ A ∈ L, ¬A ≤ H) :
    2^L.card ≤ H.index^2 := by
  let f (I : Finset (Subgroup G)) := (cosets H (total I)).card
  have pos (I) : 0 < f I := card_pos.mpr
    ⟨_,mem_cosets.mpr ⟨1,(total I).one_mem,rfl⟩⟩
  have le : f L ≤ H.index := by rw [index_eq_card]; exact count _
  apply le_trans _ (Nat.pow_le_pow_left le 2)
  apply telescope L f pos
  intro A h I J i j oi oj d
  have ai : A ≤ centralizer (total I : Set G) :=
    (include_total (mem_singleton_self A)).trans (t.commutes (singleton_subset_iff.mpr h) i
      (disjoint_singleton_left.mpr oi))
  have aj : A ≤ centralizer (total J : Set G) :=
    (include_total (mem_singleton_self A)).trans (t.commutes (singleton_subset_iff.mpr h) j
      (disjoint_singleton_left.mpr oj))
  unfold f
  rw [total_insert,total_insert]
  by_cases a : ∀ x ∈ A, ∃ u ∈ total I, x*u ∈ H
  · have no : ¬∀ x ∈ A, ∃ u ∈ total J, x*u ∈ H := fun b =>
      miss A h (((t A h).1.perfect (t A h).2).ge.trans (hidden ai aj (t.commutes i j d) a b))
    push Not at no
    obtain ⟨x,hx,p⟩ := no
    rw [mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul (card_le_card (cosets_mono H le_sup_right))
      (cosets_twice aj hx fun ⟨u,hu,v⟩ => p u hu v)
  push Not at a
  obtain ⟨x,hx,p⟩ := a
  exact Nat.mul_le_mul (cosets_twice ai hx fun ⟨u,hu,v⟩ => p u hu v)
    (card_le_card (cosets_mono H le_sup_right))

end BGT.Diameter
