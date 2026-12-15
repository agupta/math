module
public import GrowthGap.ForestTree

/-! Fewer than m kernels recover on the prescribed ball all the
information available from any family of quotients. -/

@[expose] public noncomputable section
namespace BGT.Forest
open Finset Subgroup Gap Walks Classical
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {m W D r a h : ℕ}

theorem choose_kernels (s : Alphabet S) (cap : (S^(W*m)).card < 2^m)
    (Q : Subgroup G → Prop) :
    ∃ L : Finset (Subgroup G), L.card < m ∧ (∀ H ∈ L, Q H) ∧
      ∀ x ∈ S^W, (∀ H ∈ L, x ∈ H) → ∀ K, Q K → x ∈ K := by
  by_contra! fail
  have count (j : ℕ) (L : Finset (Subgroup G)) (le : L.card+j ≤ m) (q : ∀ H ∈ L, Q H) :
      ∃ C ⊆ S^(W*j), (∀ x ∈ C, ∀ H ∈ L, x ∈ H) ∧ C.card = 2^j := by
    induction j generalizing L with
    | zero =>
      refine ⟨{1},singleton_subset_iff.mpr (one_mem_pow s.unit),?_,by simp⟩
      intro x hx H _
      rw [mem_singleton.mp hx]
      exact H.one_mem
    | succ j ih =>
      obtain ⟨x,hx,mem,K,good,out⟩ := fail L (by omega) q
      have ne : K ∉ L := fun e => out (mem K e)
      obtain ⟨C,sub,inside,card⟩ := ih (insert K L) (by rw [card_insert_of_notMem ne]; omega)
        (fun H e => (mem_insert.mp e).elim (fun h => h.symm ▸ good) (q H))
      refine ⟨C ∪ C.image (fun g => x*g),?_,?_,?_⟩
      · rw [Nat.mul_succ,add_comm]
        apply union_subset (sub.trans (pow_subset_pow_right s.unit (by omega)))
        intro t ht
        obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
        exact mem_power hx (sub hy)
      · intro t ht H h
        have v : H ∈ insert K L := mem_insert_of_mem h
        rcases mem_union.mp ht with e|e
        · exact inside t e H v
        obtain ⟨y,hy,rfl⟩ := mem_image.mp e
        exact H.mul_mem (mem H h) (inside y hy H v)
      rw [extend_code out (fun c e => inside c e K (mem_insert_self _ _)),card,pow_succ']
  obtain ⟨C,cs,_,size⟩ := count m ∅ (by simp) (by simp)
  exact cap.not_ge (size.ge.trans (card_le_card cs))

theorem halves {α : Type} (L : Finset α) (size : L.card ≤ 2^(h+1)) :
    ∃ I J : Finset α, I ∪ J = L ∧ I.card ≤ 2^h ∧ J.card ≤ 2^h := by
  obtain ⟨J,sub,e⟩ := exists_subset_card_eq (min_le_left L.card (2^h))
  refine ⟨L \ J,J,sdiff_union_of_subset sub,?_,e.le.trans (min_le_right _ _)⟩
  rw [card_sdiff_of_subset sub,e]
  rw [pow_succ] at size
  omega

variable {p : Subgroup G → Prop}

omit [DecidableEq G] in
theorem form_tree (always : p ⊤) (normal : ∀ {K}, p K → K.Normal)
    (L : Finset (Subgroup G)) (size : L.card ≤ 2^h)
    (q : ∀ H ∈ L, p H) :
    ∃ N, Tree G p h N ∧ ∀ H ∈ L, N ≤ H := by
  induction h generalizing L with
  | zero =>
    rw [pow_zero] at size
    rcases L.eq_empty_or_nonempty with e|⟨K,hK⟩
    · exact ⟨⊤,.leaf always inferInstance,by simp [e]⟩
    exact ⟨K,.leaf (q K hK) (normal (q K hK)),fun H hH => (card_le_one.mp size K hK H hH).le⟩
  | succ h ih =>
    obtain ⟨I,J,rfl,si,sj⟩ := halves L size
    obtain ⟨U,u,p⟩ := ih I si (fun H e => q H (mem_union_left _ e))
    obtain ⟨V,v,t⟩ := ih J sj (fun H e => q H (mem_union_right _ e))
    letI := u.normal
    letI := v.normal
    refine ⟨_,.fork u v,?_⟩
    intro H hH
    exact (mem_union.mp hH).elim (fun e => (commutator_le_left _ _).trans (p H e))
      (fun e => (commutator_le_right _ _).trans (t H e))

theorem Room.root_of (v : Room S m W) (always : p ⊤) (normal : ∀ {K}, p K → K.Normal)
    (size : m ≤ 2^h) :
    ∃ N, Tree G p h N ∧ ∀ x ∈ S^W, x ∈ N → ∀ K, p K → x ∈ K := by
  have le : W*m ≤ (2*m+W)*m+W :=
    (Nat.mul_le_mul_right m (by omega : W ≤ 2*m+W)).trans (Nat.le_add_right _ _)
  have cap := (card_le_card (pow_subset_pow_right v.s.unit le)).trans_lt v.cap
  obtain ⟨L,lt,q,all⟩ := choose_kernels v.s cap p
  obtain ⟨N,t,sub⟩ := form_tree always normal L (lt.le.trans size) q
  exact ⟨N,t,fun x hx mem => all x hx fun H hH => sub H hH mem⟩

theorem Room.root (v : Room S m W) (D : ℕ) (size : m ≤ 2^h) :
    ∃ N, Tree G (fun K => Admissible K D) h N ∧
      ∀ x ∈ S^W, x ∈ N → ∀ K, Admissible K D → x ∈ K :=
  v.root_of (p := fun K => Admissible K D) (top_admissible G D) (fun q => q.1) size

end BGT.Forest
