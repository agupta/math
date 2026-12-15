module
public import GrowthGap.PolynomialLift
public import GrowthGap.WideDigits

/-! No bound on the number of layers. A series generated in a ball of
radius L can be lifted using the short binary code for cyclic extensions
and a common padded code for all ranks. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Subgroup Squared
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S X T Y : Finset G} {H : Subgroup G}
  {n L R m j k : ℕ}

structure Budget (S : Finset G) (L n m R : ℕ) : Prop where
  s : Alphabet S
  lo : 2 ≤ L
  pos : 0 < n
  cap : (S^R).card < 2^m*S.card
  rank : 2^m ≤ L^n
  padded : 3*L^2*(n+1)+1 ≤ R
  cyclic : m*(2*(L*(24*n^2))+L)+1 ≤ R

namespace Budget
variable (v : Budget S L n m R)
include v

theorem limit (a : Padded S L (j+1) H) (le : j ≤ n) : j+1 ≤ n := by
  obtain ⟨A,inc,size,_⟩ := a
  have cost := (Nat.add_le_add_right
    (Nat.mul_le_mul_left (3*L^2) (Nat.succ_le_succ le)) 1).trans v.padded
  have b := (card_le_card (inc.trans (pow_subset_pow_right v.s.unit cost))).trans_lt v.cap
  rw [size] at b
  have e := Nat.lt_of_mul_lt_mul_right b
  exact ((Nat.pow_lt_pow_iff_right v.lo).mp (e.trans_le v.rank)).le

/-- Select only enough new generators to detect the remaining
characters. Their number is debited from the shared count. -/
theorem select (a : Padded S L j (gen Y)) (le : j ≤ n)
    (xs : X ⊆ S^L) (sub : gen Y ≤ gen X) :
    ∃ F ⊆ S^L, gen F ≤ gen X ∧
      ∃ k ≤ n, j+F.card ≤ k ∧ Padded S L k (gen X) ∧ Enough (gen X) (gen (F ∪ Y)) := by
  suffices ∀ m : ℕ, n ≤ j+m → ∃ F ⊆ S^L, gen F ≤ gen X ∧
      ∃ k ≤ n, j+F.card ≤ k ∧ Padded S L k (gen X) ∧ Enough (gen X) (gen (F ∪ Y))
    from this n (Nat.le_add_left _ _)
  intro m
  induction m generalizing Y j with
  | zero =>
    intro bound
    have e : Enough (gen X) (gen Y) := by
      by_contra fail
      obtain ⟨y,_,_,b⟩ := a.step v.s v.lo xs sub fail
      have := v.limit b le
      omega
    exact ⟨∅,empty_subset _,gen_le.mpr (by simp),j,le,by simp,a.mono sub,by simpa⟩
  | succ m ih =>
    intro bound
    by_cases e : Enough (gen X) (gen Y)
    · exact ⟨∅,empty_subset _,gen_le.mpr (by simp),j,le,by simp,a.mono sub,by simpa⟩
    obtain ⟨y,ys,yx,b⟩ := a.step v.s v.lo xs sub e
    have next := v.limit b le
    rw [← gen_insert] at b
    have inc : gen (insert y Y) ≤ gen X := by rw [gen_insert]; exact extend_le sub yx
    obtain ⟨F,fs,fx,k,kn,l,c,eq⟩ := ih b next inc (by omega)
    have cover : gen (insert y F) ≤ gen X := by rw [gen_insert]; exact extend_le fx yx
    refine ⟨insert y F,insert_subset ys fs,cover,k,kn,?_,c,?_⟩
    · have := card_insert_le y F; omega
    rw [insert_union,← union_insert]
    exact eq

theorem adjoin
    (ys : Y ⊆ S^L) (ts : T ⊆ S^L) (inc : gen T ≤ H) (sub : gen Y ≤ H)
    (der : ⁅H,H⁆ ≤ gen Y) (room : j+T.card ≤ n)
    (rk : PowerRank (gen Y) j) (vn : Virtual (gen Y)) :
    PowerRank (gen (T ∪ Y)) (j+T.card) ∧ Virtual (gen (T ∪ Y)) := by
  induction T using Finset.induction_on with
  | empty => simpa using And.intro rk vn
  | @insert g T ng ih =>
    obtain ⟨gs,t⟩ := insert_subset_iff.mp ts
    have le := (gen_mono (subset_insert g T)).trans inc
    have mg := inc (letter (mem_insert_self _ _))
    rw [card_insert_of_notMem ng,← Nat.add_assoc] at room
    have bound : j+T.card ≤ n := by omega
    obtain ⟨a,b⟩ := ih t le bound
    have gen_le_H : gen (T ∪ Y) ≤ H := gen_le.mpr fun _ e =>
      (mem_union.mp e).elim (fun z => le (letter z)) (fun z => sub (letter z))
    have norm := normalizes_of_comm gen_le_H (der.trans (gen_mono subset_union_right)) mg
    rw [insert_union,gen_insert,card_insert_of_notMem ng,← Nat.add_assoc]
    exact ⟨a.cyclic norm,polynomial_cyclic v.s v.lo v.pos (union_subset t ys) gs norm
      (a.mono bound) b v.cap v.cyclic⟩

theorem start_rank (sub : T ⊆ S^L) (d : FiniteDown (gen T)) :
    ∃ j ≤ n, Padded S L j (gen T) ∧ PowerRank (gen T) j ∧ Virtual (gen T) := by
  have := gen_fg T
  have low : gen (∅ : Finset G) ≤ gen T := gen_mono (empty_subset _)
  obtain ⟨F,_,inc,k,kn,sz,a,e⟩ := v.select Padded.start (Nat.zero_le n) sub low
  rw [union_empty] at e
  refine ⟨k,kn,a,⟨F,fun _ hx => inc (letter hx),by omega,?_⟩,d.virtual⟩
  intro p hp
  apply (e.powers inc p hp).of_finite_down _ d
  apply gen_le.mpr
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact (gen T).pow_mem (inc (letter hu)) p

theorem lift (p : ShortSeries (S^L) k H) :
    ∃ j ≤ n, Padded S L j H ∧ PowerRank H j ∧ Virtual H := by
  induction p with
  | start sub d => exact v.start_rank sub d
  | extend _ le c ih =>
    obtain ⟨j,ju,box,r,w⟩ := ih
    exact ⟨j,ju,box.mono le,r.extend le c,w.extend le c⟩
  | @abelian _ X Y _ xs ys sub der ih =>
    obtain ⟨j,ju,box,r,w⟩ := ih
    obtain ⟨F,fs,inc,k,kn,sz,newbox,e⟩ := v.select box ju xs sub
    obtain ⟨rk,virt⟩ := v.adjoin ys fs inc sub der (sz.trans kn) r w
    have le : gen (F ∪ Y) ≤ gen X := gen_le.mpr fun _ z =>
      (mem_union.mp z).elim (fun t => inc (letter t)) (fun t => sub (letter t))
    have := gen_fg X
    have fi := e.covers le (der.trans (gen_mono subset_union_right))
    exact ⟨k,kn,newbox,(rk.mono sz).extend le fi,virt.extend le fi⟩

end Budget
end BGT.Gap
