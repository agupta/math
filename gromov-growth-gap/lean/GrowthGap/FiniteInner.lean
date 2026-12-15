module
public import GrowthGap.FiniteMerge

/-! Simultaneous inner actions and a witness on a product. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Gap Classical
open scoped Pointwise

variable {G : Type} [Group G] {U A B H : Subgroup G} {x : G} {L : Finset (Subgroup G)}

theorem inner_form (h : x ∈ innerSet A) :
    ∃ a ∈ A, ∃ c ∈ centralizer A, x = a*c := by
  rw [innerSet,sup_comm] at h
  exact sup_form le_rfl central_norm h

theorem inner_act (a : x ∈ A) : x ∈ innerSet A := (le_sup_left : A ≤ innerSet A) a

theorem inner_fixes (c : x ∈ centralizer A) : x ∈ innerSet A :=
  (le_sup_right : centralizer A ≤ innerSet A) c

theorem central_both (a : x ∈ centralizer A) (b : x ∈ centralizer B) :
    x ∈ centralizer (A ⊔ B : Subgroup G) := by
  have t : zpowers x ≤ centralizer A := zpowers_le.mpr a
  have u : zpowers x ≤ centralizer B := zpowers_le.mpr b
  exact zpowers_le.mp (le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp t)
    (le_centralizer_iff.mp u)))

theorem Packet.inner_all [Finite G] (t : Packet U L) (good : ∀ A ∈ L, x ∈ innerSet A) :
    x ∈ innerSet (total L) := by
  induction L using Finset.induction_on generalizing x with
  | empty =>
    apply inner_fixes
    simp [total,mem_centralizer_iff]
  | @insert A L out ih =>
    obtain ⟨a,ma,c,mc,rfl⟩ := inner_form (good _ (mem_insert_self _ _))
    have ea : A ≤ centralizer (total L : Set G) :=
      (include_total (mem_singleton_self A)).trans
        (t.commutes (singleton_subset_iff.mpr (mem_insert_self _ _))
          (subset_insert _ _) (disjoint_singleton_left.mpr out))
    have rest (B) (b : B ∈ L) : c ∈ innerSet B := by
      have fix : a ∈ centralizer B := centralizer_le
        (show (B : Set G) ⊆ total L from include_total b) (ea ma)
      exact (innerSet B).mul_mem_cancel_left (inner_fixes fix) |>.mp
        (good B (mem_insert_of_mem b))
    obtain ⟨u,mu,v,mv,rfl⟩ := inner_form (ih (t.less (subset_insert A L)) rest)
    have vc : v ∈ centralizer A := (centralizer (A : Set G)).mul_mem_cancel_left
      (le_centralizer_iff.mp ea mu) |>.mp mc
    rw [total_insert,← mul_assoc]
    exact (innerSet _).mul_mem (inner_act ((A ⊔ total L).mul_mem
      ((le_sup_left : A ≤ A ⊔ total L) ma) ((le_sup_right : total L ≤ A ⊔ total L) mu)))
      (inner_fixes (central_both vc mv))

variable [DecidableEq G] [Finite G] {S : Finset G} {m r k : ℕ}

theorem Reaches.total_meets (t : Packet (gen S) L) (w : Reaches S r L) :
    Meets S r (total L) := by
  obtain ⟨K,p,h,A,a,le⟩ := w
  obtain ⟨Y,_,ys,ey⟩ := p.words
  have e : K ≤ innerSet (total L) := fun y hy => t.inner_all (fun B b => h B b hy)
  have miss : ¬gen Y ≤ centralizer (total L : Set G) := by
    intro l
    rw [ey] at l
    have d := l.trans (centralizer_le (show (A : Set G) ⊆ total L from include_total a))
    exact (t A a).2 (commutator_eq_bot_iff_le_centralizer.mpr (le.trans d))
  rw [gen_le] at miss
  push Not at miss
  obtain ⟨y,hy,n⟩ := miss
  exact ⟨_,ys hy,e (ey ▸ letter hy),n⟩

end BGT.Diameter
