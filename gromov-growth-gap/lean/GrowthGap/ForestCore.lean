module
public import GrowthGap.ForestChoice

/-! Apply the derived length reduction in the intrinsic alphabet of
a normal subgroup and transfer its generators back to the ambient group. -/

@[expose] public noncomputable section
namespace BGT.Forest
open Finset Subgroup Gap Layers Walks Classical
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] {A : Subgroup G} {m i W r : ℕ}

theorem derived_map (A : Subgroup G) (i : ℕ) :
    (Subgroup.derivedSeries A i).map A.subtype = derivedAt A i := by
  induction i with
  | zero => rw [Subgroup.derivedSeries_zero,← MonoidHom.range_eq_map,range_subtype,derivedAt]
  | succ i ih => rw [Subgroup.derivedSeries_succ,map_commutator,ih,derivedAt]

variable [DecidableEq G] {S : Finset G}

theorem Node.inside (a : Node S r A) {n : ℕ} (cap : (S^(r*n)).card < 2^m) :
    ∃ T : Finset A, Alphabet T ∧ gen T = ⊤ ∧ (T^n).card < 2^m ∧ T.image A.subtype ⊆ S^r := by
  obtain ⟨X,x,xs,hx⟩ := a.words
  let T : Finset A := X.subtype (· ∈ A)
  have e : T.image A.subtype = X := by
    ext g
    constructor
    · intro hg
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
      exact mem_subtype.mp hw
    intro hg
    have mem : g ∈ A := hx ▸ letter hg
    exact mem_image.mpr ⟨⟨g,mem⟩,mem_subtype.mpr hg,rfl⟩
  have t : Alphabet T :=
    ⟨mem_subtype.mpr x.unit,fun _ h => mem_subtype.mpr (x.inv _ (mem_subtype.mp h))⟩
  refine ⟨T,t,?_,?_,e.subset.trans xs⟩
  · apply Subgroup.map_injective A.subtype_injective
    rw [← gen_image,e,hx,← MonoidHom.range_eq_map,range_subtype]
  rw [← card_image_of_injective _ A.subtype_injective,image_pow,e]
  exact (card_le_card (flatten xs)).trans_lt cap

theorem Node.lower (a : Node S r A) (hm : 1 ≤ m)
    (cap : (S^(r*Layers.radius m)).card < 2^m) : ∃ T : Finset A, Slow T m ∧ T.image A.subtype ⊆ S^r := by
  obtain ⟨T,t,top,c,sub⟩ := a.inside cap
  exact ⟨T,⟨t,top,hm,c⟩,sub⟩

theorem Node.fg (a : Node S r A) : Group.FG A := by
  obtain ⟨X,_,_,e⟩ := a.words
  rw [← e]
  exact gen_fg X

theorem Node.finite (a : Node S W A) (fin : Finite A) : Built S W A := by
  obtain ⟨X,_,sub,rfl⟩ := a.words
  exact ⟨_,.start sub ⟨0,fin⟩⟩

theorem Node.core {R : ℕ} (a : Node S r A) (v : Room S m W)
    (cap : (S^(r*Layers.radius m)).card < 2^m) (len : r*length m ≤ W)
    (le : W ≤ R) (bad : ¬ Built S R A) : ∃ P : Subgroup G, Node S W P ∧ P ≤ A ∧ ⁅P,P⁆ = P ∧
      Infinite P ∧ ¬ Built S R P := by
  letI := a.norm
  obtain ⟨T,h,sub⟩ := a.lower v.pos cap
  have small (j : ℕ) (le : j ≤ limit m) : Node S W (derivedAt A j) := by
    obtain ⟨Y,y,ys,e⟩ := h.short le
    have n : (derivedAt A j).Normal := normalizer_eq_top_iff.mp
      (top_unique (derivedAt_norm le_normalizer_of_normal j))
    refine ⟨n,_,alpha_image A.subtype y,?_,?_⟩
    · have l := image_mono A.subtype ys
      rw [image_pow] at l
      exact (l.trans (flatten sub)).trans (pow_subset_pow_right v.s.unit len)
    rw [gen_image,e,derived_map]
  have no (j : ℕ) (hj : j ≤ limit m) : ¬ Built S R (derivedAt A j) := by
    induction j with
    | zero => exact bad
    | succ j ih =>
      have lo := Nat.le_of_succ_le hj
      exact fun b => ih lo (((small _ hj).mono v.s le).abelian ((small _ lo).mono v.s le) (commutator_le_self _) le_rfl b)
  have root := small (limit m) le_rfl
  have fail := no (limit m) le_rfl
  refine ⟨_,root,derivedAt_le A _,?_,⟨fun f => fail ((root.mono v.s le).finite f)⟩,fail⟩
  rw [← derived_map,← map_commutator,h.perfect]

end BGT.Forest
