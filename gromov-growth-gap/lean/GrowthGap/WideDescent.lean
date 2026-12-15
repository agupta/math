module
public import GrowthGap.WideKernel

/-! The mixed commutator step. A deep derived subgroup of the
rotation kernel is built separately. Commuting its generators with
active generators costs just two active letters, with a larger
conjugation radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {H : Subgroup G}
  {S X Y T U V : Finset G} {R i k b r a j m n : ℕ} {x : G}

theorem wide_lift (s : Alphabet S) (t : Alphabet T)
    (sub : T ⊆ S^r) (norm : gen S ≤ (Subgroup.normalizer (gen T)))
    (hs : H ≤ gen S) (nh : gen S ≤ (Subgroup.normalizer H)) (rep : Reps S H R)
    (eq : gen V = ⁅gen T,derivedAt H n⁆) (vs : V ⊆ S^b)
    (bound : (S^((2*k+b)*k+b)).card < 2^k)
    (kr : k ≤ r) (room : r*(2*R+1)*8^(n+1) ≤ b)
    (chain : Built (S^b) (gen V)) : Built (S^b) (gen T) := by
  have ts := gen_power sub
  have c := rep T t ts
  obtain ⟨Y,ys,y,hy⟩ := c.schreier t inf_le_left
  have normY : gen S ≤ (Subgroup.normalizer (gen Y)) := by rw [hy]; exact norm_inf norm nh
  have normV : gen S ≤ (Subgroup.normalizer (gen V)) := by
    rw [eq]; exact normalizes_bracket norm (derivedAt_norm nh n)
  have ys' : Y ⊆ S^(r*(2*R+1)) := ys.trans (flatten sub)
  have kr' := kr.trans (Nat.le_mul_of_pos_right r (by omega : 0 < 2*R+1))
  have tower := ShortTower.build s y ys' kr' normY bound room
  have le : gen V ≤ gen Y := by
    rw [eq,hy]
    refine le_inf ?_ ((comm_closed (ts.trans (derivedAt_norm nh n))).trans (derivedAt_le H _))
    rw [commutator_comm]
    exact comm_closed (((derivedAt_le H _).trans hs).trans norm)
  have last : derivedAt (gen Y) (n+1) ≤ gen V := by
    rw [eq,hy]
    exact derivedAt_cross inf_le_left inf_le_right _
  have small := Built.over tower vs le ((gen_power ys').trans normV) last chain
  rw [hy] at small
  exact small.cover inf_le_left ⟨_,c⟩

set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000000

variable {A : Finset G} {D : ℕ}

def joinStep (S A U : Finset G) (n : ℕ) := spin S (cross A U) (seed n)
def lower (S A U : Finset G) (n : ℕ) := tier S (joinStep S A U n) (seed n) 12

theorem lower_alpha (s : Alphabet S) (a : Alphabet A) (u : Alphabet U) (n : ℕ) :
    Alphabet (lower S A U n) := tier_alpha s (spin_alpha s (cross_alpha a u) _) _ _

theorem Bounded.join_normal (v : Bounded S n D) (a : Alphabet A) (u : Alphabet U)
    (as : A ⊆ S^D) (us : U ⊆ S^(seed n^3)) :
    gen S ≤ (Subgroup.normalizer (gen (joinStep S A U n))) ∧ joinStep S A U n ⊆ S^(D^3) := by
  have h := v.h
  have b : cross A U ⊆ S^(D^2) := by
    apply (cross_sub v.s as us).trans
    apply pow_subset_pow_right v.s.unit
    have := h.sd (by decide : 3 ≤ 1000)
    have := h.dlarge
    nlinarith
  refine ⟨v.normal (cross_alpha a u) (b.trans (pow_subset_pow_right v.s.unit
    (Nat.pow_le_pow_right h.dp (by decide : 2 ≤ 300000000)))),?_⟩
  apply (spin_sub v.s b (seed n)).trans
  apply pow_subset_pow_right v.s.unit
  have := h.seed_le.trans (h.pow (by decide : 0 < 2))
  rw [pow_succ D 2]
  exact (show 2*seed n+D^2 ≤ D^2*3 by omega).trans
    (Nat.mul_le_mul_left _ (by have := h.dlarge; omega))

theorem WideKernel.lower (c : WideKernel S X n D) (a : Alphabet A) (as : A ⊆ S^D)
    (an : gen S ≤ (Subgroup.normalizer (gen A))) :
    let U := tier S X (seed n) n
    let V := Squared.lower S A U n
    Alphabet V ∧ gen S ≤ (Subgroup.normalizer (gen V)) ∧
    (Built (S^(width D)) (gen V) → Built (S^(width D)) (gen A)) := by
  intro U V
  have v := c.v
  have h := v.h
  have hi := Nat.le_succ n
  have u : Alphabet U := tier_alpha v.s c.a _ _
  have us : U ⊆ S^(seed n^3) := c.short hi
  obtain ⟨fnorm,fs⟩ := v.join_normal a u as us
  have eq : gen (joinStep S A U n) = ⁅gen A,derivedAt (gen X) n⁆ := by
    rw [← c.eq hi]
    exact gen_spun_cross v.s a u (gen_power as) (gen_power us) an (c.normal hi) fnorm
  have bound : D^3*8^12 ≤ width D := by
    apply (Nat.mul_le_mul_left _ (by have := h.dlarge; omega : 8^12 ≤ D)).trans
    rw [← pow_succ]
    exact h.width_room (by decide)
  have f : Alphabet (joinStep S A U n) := spin_alpha v.s (cross_alpha a u) _
  have tower := ShortTower.build v.s f fs (h.seed_le.trans (h.pow (by decide))) fnorm
    (v.plenty le_rfl) bound
  have norm : gen S ≤ (Subgroup.normalizer (gen V)) := by
    change gen S ≤ (Subgroup.normalizer (gen (tier S (joinStep S A U n) (seed n) 12)))
    rw [tower.eq _ le_rfl]
    exact derivedAt_norm fnorm _
  exact ⟨lower_alpha v.s a u _,norm,fun chain =>
    wide_lift v.s a as an c.le c.norm c.rep eq
      (fs.trans (pow_subset_pow_right v.s.unit (h.width_room (by decide))))
        (v.plenty le_rfl) h.seed_le h.lift_room (Built.tower tower chain)⟩

end BGT.Gap.Squared
