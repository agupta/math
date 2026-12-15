module
public import GrowthGap.WideChain

/-! Termination of finite-by-nilpotent active subgroups. The same
ambient conjugator length suffices at every derived layer, so
the radius multiplier at a layer is only eight. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
  {D n m r b k L : ℕ}

set_option exponentiation.threshold 1000000000

theorem down_step (s : Alphabet S) (t : Alphabet T)
    (norm : gen S ≤ (Subgroup.normalizer (gen T))) (d : FiniteDown (gen T))
    (cap : (S^((2*k+b)*k+b)).card < 2^k)
    (sub : T ⊆ S^r) (low : k ≤ r) (room : (derivedCost 2)^m*r ≤ b) :
    Built (S^b) (gen T) ∨ L^m*(sectionBall S (gen T) r).card ≤
      (sectionBall S (gen T) (extent 2 L m r)).card := by
  induction m generalizing T r with
  | zero => right; simp [extent]
  | succ m ih =>
    by_cases fin : Finite (gen T)
    · exact Or.inl (.start fin)
    rw [pow_succ,mul_assoc] at room
    have rb := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (8:ℕ)^m)).trans room
    change 8*r ≤ b at rb
    have e : r*8^1 ≤ b := by rw [pow_one,mul_comm]; exact rb
    have tower := ShortTower.build s t sub low norm cap e
    let V := tier S T k 1
    have eq : gen V = ⁅gen T,gen T⁆ := tower.eq _ le_rfl
    have vs : V ⊆ S^(derivedCost 2*r) := by
      change V ⊆ S^(8*r)
      rw [mul_comm]
      exact tier_size s sub low 1
    have vd : FiniteDown (gen V) := eq.symm ▸ d.mono (commutator_le_self _)
    have vn : gen S ≤ (Subgroup.normalizer (gen V)) := by rw [eq]; exact normalizes_bracket norm norm
    have next : k ≤ derivedCost 2*r := by unfold derivedCost; omega
    rcases ih (tier_alpha s t k 1) vn vd vs next room with done|large
    · exact Or.inl (done.tower tower)
    rw [eq] at large
    exact Or.inr (layer_extend s sub d ⟨fin⟩ (extent_step 2 L m r)
      (by unfold derivedCost; omega) large)

namespace Bounded
variable (v : Bounded S n D)
include v

theorem below (le : m ≤ radius D) : (S^m).card < 2^(seed n) :=
  (card_at v.s le).trans_lt v.small

theorem plenty (le : b ≤ width D) :
    (S^((2*seed n+b)*seed n+b)).card < 2^(seed n) := by
  have h := v.h
  have a : seed n ≤ width D := h.seed_le.trans (h.pow (by decide))
  apply v.below
  calc
    _ ≤ 3*width D*D + width D := Nat.add_le_add (Nat.mul_le_mul (by omega) h.seed_le) le
    _ = width D*(3*D+1) := by ring
    _ ≤ width D*D^2 := Nat.mul_le_mul_left _ (by have := h.dlarge; nlinarith)
    _ ≤ _ := by rw [width,← pow_add]; exact h.radius_room (by decide)

theorem normal (t : Alphabet T) (sub : T ⊆ S^(width D)) :
    gen S ≤ (Subgroup.normalizer (gen (spin S T (seed n)))) :=
  short_normal v.s t sub (v.plenty le_rfl)

omit v in
theorem extent_cost (h : Scale n D) : 1+extent 2 D (n+1) D ≤ radius D := by
  have a : derivedCost 2^(n+1) ≤ D := h.tier_budget.trans h.seed_le
  have b : (3*D+1)*(n+1)+1 ≤ D^4 := by
    have l := h.dlarge
    have nd := h.nd
    have z := Nat.mul_le_mul (by omega : 3*D+1 ≤ 4*D) (by omega : n+1 ≤ 2*D)
    rw [show 4*D*(2*D) = D^2*8 by ring] at z
    rw [show D^4 = D^2*D^2 by ring]
    have := h.pow (by decide : 0 < 2)
    exact (by omega : (3*D+1)*(n+1)+1 ≤ D^2*9).trans
      (Nat.mul_le_mul_left _ (by omega))
  unfold extent
  apply (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_right _ a) b) 1).trans
  rw [← sq,← pow_add]
  have z := pow_pos h.dp (2+4)
  exact (by omega : 1+D^(2+4) ≤ D^(2+4)*2).trans
    ((Nat.mul_le_mul_left _ h.dt).trans
      ((pow_succ _ _).symm.le.trans (h.radius_room (by decide))))

theorem finish (t : Alphabet T) (sub : T ⊆ S^D)
    (norm : gen S ≤ (Subgroup.normalizer (gen T))) (d : FiniteDown (gen T)) :
    Built (S^(width D)) (gen T) := by
  have h := v.h
  have q : derivedCost 2^(n+1)*D ≤ width D :=
    (Nat.mul_le_mul_right _ (h.tier_budget.trans h.seed_le)).trans
      ((sq D).symm.le.trans (h.width_room (by decide)))
  apply (down_step (L := D) v.s t norm d (v.plenty le_rfl) sub h.seed_le q).resolve_right
  have vol := (card_at v.s (extent_cost h)).trans v.cap
  have a : (S^(1+extent 2 D (n+1) D)).card ≤ D^n*(S^1).card := by
    rw [pow_one]
    rw [sq n,pow_mul] at vol
    exact vol.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.two_pow _))
  have bd := section_relative v.s (gen T) a le_rfl
  have e := bd.trans (Nat.mul_le_mul_left _
    (card_le_card (section_mono v.s (show 1+1 ≤ D from h.dt))))
  have g : 0 < (sectionBall S (gen T) D).card := card_pos.mpr ⟨_,(section_alpha v.s _ _).unit⟩
  exact fun bad => (Nat.pow_lt_pow_right h.dt (Nat.lt_succ_self n)).not_ge
    (Nat.le_of_mul_le_mul_right (bad.trans e) g)

end Bounded
end BGT.Gap.Squared
