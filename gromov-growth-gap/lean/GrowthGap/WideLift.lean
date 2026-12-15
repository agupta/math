module
public import GrowthGap.WideDigits
public import GrowthGap.SquareLift

/-! A single rank budget throughout the short chain. The lift through
a cyclic step needs slow conjugation for only 16^n powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup Classical
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S X T Y : Finset G} {H : Subgroup G}
  {n D j k : ℕ} {g : G}

set_option exponentiation.threshold 3000000000

theorem Scale.wide_section_room (h : Scale n D) :
    1+4^n*(radius D*D^2) ≤ wideRadius D := by
  have b := (Nat.pow_le_pow_left (by decide : 4 ≤ 16) n).trans h.powers
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) 1).trans
  rw [radius,← pow_add,← pow_succ']
  have p := pow_pos h.dp (1000000000+2+1)
  exact (by omega : 1+D^(1000000000+2+1) ≤ D^(1000000000+2+1)*2).trans
    ((Nat.mul_le_mul_left _ h.dt).trans
      ((pow_succ _ _).symm.le.trans (h.wide_room (by decide))))

namespace Wide
variable (v : Wide S n D)
include v

theorem section_scale (H : Subgroup G) :
    ∃ R : ℕ, radius D*D^2 ≤ R ∧
      (sectionBall S H (4*R)).card ≤ 2^n*(sectionBall S H R).card := by
  let f := fun i : ℕ => (sectionBall S H (4^i*(radius D*D^2))).card
  have cap := v.below (m := wideRadius D) le_rfl (by decide : 0 < 1)
  have bd := section_relative v.s H cap v.h.wide_section_room
  have last : f n ≤ (2^n)^n*f 0 := by
    rw [← pow_mul,← sq n]
    apply bd.trans
    unfold f
    rw [pow_zero,one_mul]
    exact Nat.mul_le_mul_left _ (card_le_card (section_mono v.s
      (v.h.dt.trans ((v.h.pow (by decide : 0 < 1000000000)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos v.h.dp 2))))))
  obtain ⟨i,_,b⟩ := ratio_from f v.h.np last
  refine ⟨4^i*(radius D*D^2),Nat.le_mul_of_pos_left _ (by positivity),?_⟩
  unfold f at b
  rwa [pow_succ' 4 i,mul_assoc] at b

theorem adapted (ys : Y ⊆ S^(radius D)) (gs : g ∈ S^(radius D))
    (hg : g ∈ (Subgroup.normalizer (gen Y))) :
    ∃ B, Alphabet B ∧ gen B = gen Y ∧ Slow B g (16^n) := by
  obtain ⟨R,r,cap⟩ := v.section_scale (gen Y)
  let W := sectionBall S (gen Y) R
  let M := 16^n
  have lim : radius D*(2^n*M) ≤ R :=
    (Nat.mul_le_mul_left _ ((Nat.mul_le_mul v.h.two_pow v.h.powers).trans_eq (sq D).symm)).trans r
  have z : (conjugates g W (2^n*M)*W).card ≤ 2^n*W.card :=
    (card_le_card (section_limit v.s gs hg lim)).trans cap
  obtain ⟨i,_,a⟩ := step_small (section_alpha v.s (gen Y) R) z
  refine ⟨_,alpha_conjugates g (section_alpha v.s (gen Y) R) (i*M),?_,a⟩
  apply le_antisymm (gen_le.mpr (fun _ hx => section_conjugates hg hx))
  have p := section_gen v.s ys ((Nat.le_mul_of_pos_right _ (pow_pos v.h.dp 2)).trans r)
  exact p.ge.trans (gen_mono (sub_conjugates _ _ _))

theorem extend (Y : Finset G) (ys : Y ⊆ S^(radius D)) (g : G) (gs : g ∈ S^(radius D))
    (norm : g ∈ (Subgroup.normalizer (gen Y))) (rk : PowerRank (gen Y) n) (virt : Virtual (gen Y)) :
    Virtual (extendBy (gen Y) g) := by
  obtain ⟨B,b,e,slow⟩ := v.adapted ys gs norm
  rw [← e] at norm rk virt ⊢
  exact slow_lift b norm virt rk slow

theorem adjoin
    (ys : Y ⊆ S^(radius D)) (ts : T ⊆ S^(radius D)) (inc : gen T ≤ H) (sub : gen Y ≤ H)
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
    exact ⟨a.cyclic norm,v.extend (T ∪ Y) (union_subset t ys) g gs norm (a.mono bound) b⟩

theorem start_rank (sub : T ⊆ S^(radius D)) (d : FiniteDown (gen T)) :
    ∃ j ≤ n, Padded S (radius D) j (gen T) ∧ PowerRank (gen T) j ∧ Virtual (gen T) := by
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

theorem lift (p : ShortSeries (S^(radius D)) k H) :
    ∃ j ≤ n, Padded S (radius D) j H ∧ PowerRank H j ∧ Virtual H := by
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

end Wide
end BGT.Gap.Squared
