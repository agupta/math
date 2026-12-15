module
public import GrowthGap.FinitePrimitive

/-! Locating a minimal normal subgroup by a short normal closure. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Gap Classical
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] {U A B N J K V : Subgroup G} {m i j r : ℕ}

def innerSet (A : Subgroup G) := A ⊔ centralizer A

theorem inner_norm (h : U ≤ (Subgroup.normalizer A)) : U ≤ (Subgroup.normalizer (innerSet A)) := by
  apply stable_of_turn
  intro g hg
  unfold innerSet turn
  rw [Subgroup.map_sup]
  exact sup_le_sup (turn_eq.mpr (h hg)).le (turn_eq.mpr (stable_centralizer h hg)).le

theorem Atom.contains (a : Atom U A) (p : Part U K) (out : ¬K ≤ centralizer A) :
    A ≤ K := by
  have n := normalizes_bracket p.norm a.norm
  have sub := comm_closed (p.le.trans a.norm)
  have e := (a.small _ sub n).resolve_left (fun t => out
    (commutator_eq_bot_iff_le_centralizer.mp t))
  rw [commutator_comm] at e
  exact e.ge.trans (comm_closed (a.le.trans p.norm))

theorem Atom.survives (a : Atom U A) (n : ⁅A,A⁆ ≠ ⊥)
    (p : Part U K) (miss : ¬K ≤ innerSet A) (le : A ≤ J) : A ≤ ⁅K,J⁆ := by
  have k : A ≤ K :=
    a.contains p (fun h => miss (h.trans (show centralizer A ≤ innerSet A from le_sup_right)))
  exact (a.perfect n).ge.trans (commutator_mono k le)

variable [DecidableEq G] {S : Finset G}

structure Located (S : Finset G) (r : ℕ) (A : Subgroup G) : Prop
    extends Part (gen S) A where
  words : ∃ T : Finset G, Alphabet T ∧ T ⊆ S^r ∧ gen T = A

theorem Located.pad (a : Located S i A) (s : Alphabet S) (le : i ≤ j) :
    Located S j A := by
  obtain ⟨T,t,sub,e⟩ := a.words
  exact ⟨a.toPart,T,t,sub.trans (pow_subset_pow_right s.unit le),e⟩

theorem Located.witness (a : Located S i A) (n : A ≤ innerSet N)
    (le : N ≤ A) (non : ⁅N,N⁆ ≠ ⊥) :
    ∃ x ∈ S^i, x ∈ innerSet N ∧ x ∉ centralizer N := by
  obtain ⟨T,_,sub,e⟩ := a.words
  by_contra! h
  have incl : gen T ≤ centralizer N :=
    gen_le.mpr fun x hx => h _ (sub hx) (n (e ▸ letter hx))
  rw [e] at incl
  exact non (commutator_eq_bot_iff_le_centralizer.mpr (le.trans incl))

variable [Finite G]

theorem locate (s : Alphabet S) (cap : Nat.card G < 2^m) (a : Atom (gen S) A)
    {x : G} (hx : x ∈ S^i) (inset : x ∈ innerSet A) (active : x ∉ centralizer A) :
    ∃ K : Subgroup G, Located S (2*m+i) K ∧ K ≤ innerSet A ∧ A ≤ K := by
  let T := sectionBall S (innerSet A) i
  have sub : T ⊆ S^i := fun _ h => (section_spec.mp h).1
  have t := section_alpha s (innerSet A) i
  have n := short_normal s t sub ((count _).trans_lt cap)
  have u := spin_sub s sub m
  have loc : Located S (2*m+i) (gen (spin S T m)) :=
    ⟨⟨gen_power u,n⟩,_,spin_alpha s t m,u,rfl⟩
  have mem : x ∈ gen (spin S T m) := letter (spin_base s (section_spec.mpr ⟨hx,inset⟩))
  exact ⟨_,loc,spin_le_of_norm (inner_norm a.norm)
    (gen_le.mpr fun _ h => (section_spec.mp h).2) _,a.contains loc.toPart (fun h => active (h mem))⟩

theorem Located.bracket (a : Located S i A) (b : Located S j B)
    (s : Alphabet S) (cap : Nat.card G < 2^m) (size : 2*m+2*i+2*j ≤ r) :
    Located S r ⁅A,B⁆ := by
  obtain ⟨X,x,xs,rfl⟩ := a.words
  obtain ⟨Y,y,ys,rfl⟩ := b.words
  have t := cross_alpha x y
  have l := cross_sub s xs ys
  have u := spin_sub s l m
  have n := short_normal s t l ((count _).trans_lt cap)
  have e := gen_spun_cross s x y a.le b.le a.norm b.norm n
  exact ⟨⟨e.ge.trans (gen_power u),normalizes_bracket a.norm b.norm⟩,_,
    spin_alpha s t m,u.trans (pow_subset_pow_right s.unit (by omega)),e⟩

end BGT.Diameter
