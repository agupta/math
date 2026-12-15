module
public import GrowthGap.StageDigits

/-! Decode products from the earlier stages to the later ones.
This keeps a free final letter, giving a contradiction with relative
volume growth alone. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D n : ℕ} {x y : G}

theorem MixedDetector.decode (M : MixedDetector S u D)
    {f : Fin D → G} {C : Finset G} (len : ∀ i, f i ∈ S^(digitRadius u D))
    (lim : ∀ i, M.Limited (f i))
    (sep : ∀ i j, i ≠ j → (D:ℝ)^109*M.a ≤ |M.Z.d (f i)-M.Z.d (f j)|)
    (le : n ≤ u.count) (sub : C ⊆ S^(codeRadius u D n))
    (tail : ∀ x ∈ C, M.Suffix n x) :
    Set.InjOn (fun p : Fin D × G => f p.1*p.2) ↑((univ : Finset (Fin D)) ×ˢ C) := by
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy e
  change f i*x = f j*y at e
  have xi : x ∈ C := (mem_product.mp hx).2
  have yi : y ∈ C := (mem_product.mp hy).2
  have eq : i = j := by
    by_contra ne
    have a := M.decode_error (len i) (sub xi) (lim i) (tail _ xi) le
    have b := M.decode_error (len j) (sub yi) (lim j) (tail _ yi) le
    rw [e] at a
    apply M.decode_gap.not_ge
    apply (sep i j ne).trans
    rw [two_mul]
    exact (abs_sub_le _ (M.Z.d (f j*y)) _).trans
      (add_le_add (by rwa [abs_sub_comm]) b)
  subst j
  exact Prod.ext rfl (mul_left_cancel e)

namespace Roster
variable (L : Roster S u D) {J : Finset (Fin (u.count))}
  (cmp : ∀ i ∈ J, ∀ j ∈ J, (L.obs i).a ≤ (L.obs j).a * D)

theorem pack
    (digits : ∀ i (hi : i ∈ J), Digits (L.earlier cmp i hi))
    (K : Finset (Fin (u.count))) (inc : K ⊆ J) :
    ∃ C ⊆ S^(codeRadius u D K.card), C.card = D^K.card*S.card ∧
      ∀ i ∈ J, (∀ j ∈ K, i < j) → ∀ x ∈ C, (L.obs i).Suffix K.card x := by
  induction K using Finset.induction_on_min with
  | empty =>
    simp only [card_empty]
    refine ⟨S,by simp [codeRadius],by simp,?_⟩
    exact fun i _ _ _ hx => (L.obs i).letter_suffix hx
  | insert i K first ih =>
    have hi := inc (mem_insert_self i K)
    have out : i ∉ K := fun a => (lt_irrefl i) (first _ a)
    obtain ⟨C,sub,size,tail⟩ := ih ((subset_insert _ _).trans inc)
    obtain ⟨f,len,lim,prev,sep⟩ := digits i hi
    let A := (univ : Finset (Fin D)) ×ˢ C
    let F (p : Fin D × G) := f p.1*p.2
    have le : K.card ≤ u.count := K.card_le_univ.trans_eq (Fintype.card_fin _)
    have inj : Set.InjOn F A := (L.obs i).decode len lim sep le sub (tail i hi first)
    rw [card_insert_of_notMem out]
    refine ⟨A.image F,?_,?_,?_⟩
    · intro z hz
      obtain ⟨⟨a,x⟩,hx,rfl⟩ := mem_image.mp hz
      have e : digitRadius u D + codeRadius u D K.card = codeRadius u D (K.card+1) := by
        unfold codeRadius; ring
      rw [← e]
      exact mem_power (len a) (sub (mem_product.mp hx).2)
    · rw [card_image_of_injOn inj]
      simp only [A,card_product,card_univ,Fintype.card_fin,size,pow_succ',mul_assoc]
    intro j hj lt z hz
    obtain ⟨⟨a,x⟩,hx,rfl⟩ := mem_image.mp hz
    have xi : x ∈ C := (mem_product.mp hx).2
    obtain ⟨b,d⟩ := prev j (mem_filter.mpr ⟨hj,lt _ (mem_insert_self i K)⟩) a
    exact (L.obs j).prepend_suffix (len a) (sub xi) b d
      (tail j hj (fun k hk => lt k (mem_insert_of_mem hk)) x xi) le

end Roster

theorem Sequence.pack {w : ℕ} (L : Sequence S S w D (stages w)) {J : Finset (Fin (stages w))}
    (cmp : ∀ i ∈ J, ∀ j ∈ J, (L.obs i).a ≤ (L.obs j).a * D)
    (digits : ∀ i (hi : i ∈ J), Digits (L.roster.earlier cmp i hi))
    (K : Finset (Fin (stages w))) (inc : K ⊆ J) :
    ∃ C ⊆ S^(codeRadius (relativePlan w) D K.card), C.card = D^K.card*S.card ∧
      ∀ i ∈ J, (∀ j ∈ K, i < j) → ∀ x ∈ C, (L.obs i).Suffix K.card x :=
  L.roster.pack cmp digits K inc

theorem Frame.code_reach {w : ℕ} (h : Frame w D) (le : n ≤ stages w) :
    codeRadius (relativePlan w) D n ≤ reach w D := by
  apply (h.sized.code_inside le).trans
  exact ((Nat.le_mul_of_pos_left _ (pow_pos h.dp 2)).trans
    (Nat.le_add_right _ _)).trans h.window_reach

theorem Frame.reduced {w : ℕ} (h : Frame w D)
    (digits : ∀ {G : Type} [Group G] [DecidableEq G] {S : Finset G}
      {M : MixedDetector S (relativePlan w) D} (L : Observers M), Digits L) : ReducedGap w D := by
  intro G inst dec S v
  apply h.sequence_goal v
  intro L
  obtain ⟨J,large,cmp⟩ := L.roster.select (show (relativePlan w).bands*w^12 < (relativePlan w).count by
    change w^8*w^12 < w^30
    rw [← pow_add]
    exact Nat.pow_lt_pow_right h.two (by decide))
  obtain ⟨C,sub,size,_⟩ := L.pack cmp (fun _ _ => digits _) J (Subset.refl _)
  have length := h.code_reach (J.card_le_univ.trans_eq (Fintype.card_fin _))
  have b := ((card_le_card sub).trans
    (card_le_card (pow_subset_pow_right v.alpha.unit length))).trans v.relative
  rw [size] at b
  exact (Nat.pow_lt_pow_right h.dt large).not_ge
    (Nat.le_of_mul_le_mul_right b (card_pos.mpr ⟨1,v.alpha.unit⟩))

end BGT.Gap
