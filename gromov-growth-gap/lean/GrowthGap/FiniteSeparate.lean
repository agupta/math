module
public import GrowthGap.FiniteClean

/-! Locating a nontrivial normal subgroup separated by bounded groups. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Gap Classical
open scoped Pointwise

variable {G : Type} [Group G] {U A H : Subgroup G} {m b r : ℕ}

def Separated (G : Type) [Group G] (B : ℕ) :=
  ∀ x : G, x ≠ 1 → ∃ (F : Type) (_ : Group F) (_ : Finite F) (q : G →* F),
    Function.Surjective q ∧ Nat.card F ≤ B ∧ q x ≠ 1

variable [Finite G]

theorem Clean.separated (h : Clean G) (small : SmallSections G b)
    (sub : ∀ A : Subgroup G, Atom ⊤ A → H ≤ innerSet A) : Separated H (b^b) := by
  intro x ne
  obtain ⟨N,a,out⟩ := h.detect (x := x.val) (fun e => ne (Subtype.ext e))
  obtain ⟨J,t,_⟩ := get_atom (U := N) (N := N) ⟨le_rfl,le_normalizer⟩ a.ne
  have some : ∃ A ∈ family ⊤ J, x.val ∉ centralizer A := by
    by_contra! no
    apply out
    apply zpowers_le.mp
    apply le_centralizer_iff.mpr
    rw [← a.cover t.le t.ne]
    exact total_le.mpr fun A hA => le_centralizer_iff.mp (zpowers_le.mpr (no _ hA))
  obtain ⟨A,hA,z⟩ := some
  have c := family_atom a.norm t hA
  letI := a.fragment c
  have inc : H ≤ (Subgroup.normalizer A) := (sub _ a).trans (sup_le c.norm
    ((centralizer_le (show (A : Set G) ⊆ N from c.le)).trans central_norm))
  let f := byConj inc
  have size := small.size A
  refine ⟨f.range,inferInstance,inferInstance,f.rangeRestrict,f.rangeRestrict_surjective,
    (Subgroup.card_le_card_group _).trans ((autos_card A).trans
      ((Nat.pow_le_pow_right Nat.card_pos size).trans (Nat.pow_le_pow_left size _))),?_⟩
  intro e
  have k : x ∈ f.ker := MonoidHom.mem_ker.mpr (congrArg Subtype.val e)
  exact z (byConj_kernel inc ⟨x,k,rfl⟩)

def allAtoms (G : Type) [Group G] [Finite G] :=
  letI := Fintype.ofFinite (Subgroup G)
  univ.filter (fun A : Subgroup G => Atom ⊤ A)

theorem mem_all : A ∈ allAtoms G ↔ Atom ⊤ A := by
  letI := Fintype.ofFinite (Subgroup G)
  simp [allAtoms]

theorem weight_lt {K : Subgroup G} (cap : Nat.card G < 2^m) : weight K < m :=
  Nat.log_lt_of_lt_pow Nat.card_pos.ne' (K.card_le_card_group.trans_lt cap)

theorem cap_two [Nontrivial G] (cap : Nat.card G < 2^m) : 2 ≤ m := by
  have two := LinearLength.double_of_lt (bot_lt_top (α := Subgroup G))
  rw [Subgroup.card_bot,Subgroup.card_top,mul_one] at two
  have e : 2^1 < (2:ℕ)^m := two.trans_lt cap
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp e

def locateRadius (b m : ℕ) := reach b m m * m^8

theorem Clean.locate [Nontrivial G] [DecidableEq G] {S : Finset G}
    (h : Clean G) (big : 2 ≤ b) (small : SmallSections G b)
    (s : Alphabet S) (top : gen S = ⊤) (cap : Nat.card G < 2^m) :
    ∃ K : Subgroup G, Located S (locateRadius b m) K ∧ K ≠ ⊥ ∧ Separated K (b^b) := by
  have p : Packet ⊤ (allAtoms G) := fun A a => ⟨mem_all.mp a,h.non (mem_all.mp a)⟩
  obtain ⟨A,a,_⟩ := get_atom (U := (⊤ : Subgroup G)) (N := ⊤)
    ⟨le_rfl,le_normalizer⟩ top_ne_bot
  have ne : (allAtoms G).Nonempty := ⟨_,mem_all.mpr a⟩
  have all (B) (hB : B ∈ allAtoms G) : Meets S (reach b m m) B := by
    have act := p B hB
    have hit := meet_atom s big small cap (show Atom (gen S) B by rw [top]; exact act.1) act.2
    obtain ⟨x,hx,t,w⟩ := hit
    exact ⟨x,s.pad hx (reach_mono _ _ (weight_lt cap).le),t,w⟩
  have two := cap_two cap
  obtain ⟨K,u,incl,B,k,le⟩ := assemble s cap (reach_base (n := m) big (by omega))
    (top.symm ▸ p) ne two (p.bound.trans (weight_lt cap).le) all
  exact ⟨K,u,fun e => (p B k).1.ne (eq_bot_iff.mpr (le.trans e.le)),
    h.separated small (fun A t => incl _ (mem_all.mpr t))⟩

end BGT.Diameter
