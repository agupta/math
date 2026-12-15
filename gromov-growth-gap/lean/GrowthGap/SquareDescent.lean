module
public import GrowthGap.SquarePool

/-! Lifting the output of one mixed step, staying in the metric
of the original ambient alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S A X U : Finset G}
  {n D i j t a : ℕ}

set_option exponentiation.threshold 1000000000

theorem Small.width_cap (v : Small S n D) :
    (S^((2*n^2+width D)*n^2+width D)).card < 2^(n^2) := by
  have h := v.h
  have w : n^2 ≤ width D := h.sq_le.trans (h.pow (by decide))
  have b : 2*n^2+width D ≤ 3*width D := by omega
  apply v.below
  calc
    _ ≤ 3*width D*D + width D := Nat.add_le_add_right (Nat.mul_le_mul b h.sq_le) _
    _ = width D*(3*D+1) := by ring
    _ ≤ width D*D^2 := Nat.mul_le_mul_left _ (by have := h.dlarge; nlinarith)
    _ ≤ _ := by rw [width,← pow_add]; exact h.radius_room (by decide)

theorem Scale.lift_room (h : Scale n D) :
    D*(2*radius (base (child n))+1)*8^(n+1) ≤ width D := by
  have b : 2*radius (base (child n))+1 ≤ D^2 := by
    have := h.pair_budget.trans h.seed_le
    have := h.dt
    nlinarith
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ b) (h.tier_budget.trans h.seed_le)).trans
  rw [← pow_succ',← pow_succ]
  exact h.width_room (by decide)

theorem Small.first_normal (v : Small S n D) (a : Alphabet A) (u : Alphabet U)
    (as : A ⊆ S^D) (us : U ⊆ S^(seed n^3)) :
    gen S ≤ (Subgroup.normalizer (gen (first S A U n))) ∧ first S A U n ⊆ S^(D^3) := by
  have h := v.h
  have b : cross A U ⊆ S^(D^2) := by
    apply (cross_sub v.s as us).trans
    apply pow_subset_pow_right v.s.unit
    have := h.sd (by decide : 3 ≤ 1000)
    have := h.dlarge
    nlinarith
  refine ⟨v.normal (cross_alpha a u) (b.trans (pow_subset_pow_right v.s.unit
    (Nat.pow_le_pow_right h.dp (by decide)))),?_⟩
  apply (spin_sub v.s b (n^2)).trans
  apply pow_subset_pow_right v.s.unit
  have := h.sq_le.trans (h.pow (by decide : 0 < 2))
  rw [pow_succ D 2]
  exact (show 2*n^2+D^2 ≤ D^2*3 by omega).trans
    (Nat.mul_le_mul_left _ (by have := h.dlarge; omega))

theorem Kernel.descend (c : Kernel S X n D) (a : Alphabet A) (as : A ⊆ S^D)
    (an : gen S ≤ (Subgroup.normalizer (gen A))) :
    let U := tier S X (n^2) n
    let V := Squared.descend S A U n
    Alphabet V ∧ gen S ≤ (Subgroup.normalizer (gen V)) ∧
    (ShortChain (S^(width D)) (gen V) → ShortChain (S^(width D)) (gen A)) := by
  intro U V
  have v := c.v
  have h := v.h
  have hi := Nat.le_succ n
  have u : Alphabet U := tier_alpha v.s c.a _ _
  have us : U ⊆ S^(seed n^3) := c.short hi
  obtain ⟨fnorm,fs⟩ := v.first_normal a u as us
  have eq : gen (first S A U n) = ⁅gen A,derivedAt (gen X) n⁆ := by
    rw [← c.eq hi]
    exact gen_spun_cross v.s a u (gen_power as) (gen_power us) an (c.normal hi) fnorm
  have bound : D^3*8^12 ≤ width D := by
    apply (Nat.mul_le_mul_left _ (by have := h.dlarge; omega : 8^12 ≤ D)).trans
    rw [← pow_succ]
    exact h.width_room (by decide)
  have f : Alphabet (first S A U n) := spin_alpha v.s (cross_alpha a u) _
  have tower := ShortTower.build v.s f fs (h.sq_le.trans (h.pow (by decide))) fnorm
    v.width_cap bound
  have norm : gen S ≤ (Subgroup.normalizer (gen V)) := by
    change gen S ≤ (Subgroup.normalizer (gen (tier S (first S A U n) (n^2) 12)))
    rw [tower.eq _ le_rfl]
    exact derivedAt_norm fnorm _
  exact ⟨descend_alpha v.s a u _,norm,fun chain =>
    mixed_lift v.s a as an c.le c.norm c.rep eq
      (fs.trans (pow_subset_pow_right v.s.unit (h.width_room (by decide))))
        v.width_cap h.sq_le h.lift_room (tower.lift chain)⟩

end BGT.Gap.Squared
