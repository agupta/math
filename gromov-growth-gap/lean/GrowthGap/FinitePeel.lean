module
public import GrowthGap.FiniteChain

/-! A nontrivial normal subgroup of bounded ambient diameter in
any finite insoluble group with bounded simple sections. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Forest Gap Classical
open scoped Pointwise

variable {G F : Type} [Group G] [Group F] {m b r E : ℕ}

def solCost (m E : ℕ) := Layers.length m*E*(m+1)
def resCost (b m E : ℕ) := width (m*b^b)*E*(m+1)
def sectionCost (b m E : ℕ) := resCost b m E+(2*resCost b m E+1)*solCost m E
def peelCost (b m E : ℕ) :=
  max (solCost m E) ((2*m+locateRadius b m)*sectionCost b m E)

theorem Located.normal [DecidableEq G] {S : Finset G} {A : Subgroup G}
    (p : Located S r A) (top : gen S = ⊤) : A.Normal :=
  normalizer_eq_top_iff.mp (top_unique (top.ge.trans p.norm))

variable [Finite G] [DecidableEq G] {S : Finset G}

theorem lift_node (s : Alphabet S) (top : gen S = ⊤) (cap : Nat.card G < 2^m)
    [DecidableEq F] {q : G →* F} (sur : Function.Surjective q)
    {K : Subgroup F} (p : Located (S.image q) r K) :
    ∃ H : Subgroup G, Node S (2*m+r) H ∧ H.map q = K := by
  have t : gen (S.image q) = ⊤ := by
    rw [gen_image,top,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr sur]
  letI := p.normal t
  let T := sectionBall S (K.comap q) r
  have sub : T ⊆ S^r := fun _ h => (section_spec.mp h).1
  have a := section_alpha s (K.comap q) r
  have n := short_normal s a sub ((count _).trans_lt cap)
  let H := gen (spin S T m)
  have hn : H.Normal := normalizer_eq_top_iff.mp (top_unique (top.ge.trans n))
  refine ⟨H,⟨hn,_,spin_alpha s a m,spin_sub s sub _,rfl⟩,le_antisymm ?_ ?_⟩
  · apply map_le_iff_le_comap.mpr
    exact spin_le_of_norm le_normalizer_of_normal
      (gen_le.mpr fun _ h => (section_spec.mp h).2) _
  obtain ⟨X,_,xs,e⟩ := p.words
  rw [← image_pow] at xs
  apply e.ge.trans
  apply gen_le.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (xs hx)
  have mem : y ∈ K.comap q := e ▸ letter hx
  exact mem_map_of_mem q (letter (spin_base s (section_spec.mpr ⟨hy,mem⟩)))

theorem peel (s : Alphabet S) (top : gen S = ⊤) (big : 2 ≤ b) (small : SmallSections G b)
    (cap : Nat.card G < 2^m) (o : Orders G E) (no : ¬Group.IsSolvable G) :
    ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ ∀ x ∈ H, x ∈ S^peelCost b m E := by
  obtain ⟨F,_,_,q,sur,sol,h⟩ := clean_image no
  letI := Finite.of_surjective q sur
  have t : gen (S.image q) = ⊤ := by
    rw [gen_image,top,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr sur]
  have low := (Nat.card_le_card_of_surjective q sur).trans_lt cap
  obtain ⟨K,p,ne,sep⟩ := h.locate big (small.image sur) (alpha_image q s) t low
  obtain ⟨H,u,eq⟩ := lift_node s top cap sur p
  have nz : H ≠ ⊥ := fun e => ne (eq.symm.trans (by rw [e,Subgroup.map_bot]))
  have a : Separated (H.map q) (b^b) := eq.symm ▸ sep
  have d : Cayley (H.map q) (resCost b m E) :=
    a.diameter (Nat.pow_pos (by omega)) ((H.map q).card_le_card_group.trans_lt low) ((o.image sur).sub _)
  have kv : Cayley (q.subgroupMap H).ker (solCost m E) :=
    soluble (restrict_soluble sol H)
      ((q.subgroupMap H).ker.card_le_card_group.trans_lt
        (H.card_le_card_group.trans_lt cap)) ((o.sub H).sub _)
  have ball : Cayley H (sectionCost b m E) := d.extension (q.subgroupMap_surjective H) kv
  exact ⟨H,u.norm,nz,fun x hx => s.pad (ball.of_node u hx) (le_max_right _ _)⟩

end BGT.Diameter
