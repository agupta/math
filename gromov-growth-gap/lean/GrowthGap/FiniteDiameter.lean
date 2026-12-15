module
public import GrowthGap.FiniteScale

/-! Additive iteration of the diameter bound for a short normal
subgroup. The original size and order bounds are shared by all quotients. -/

@[expose] public noncomputable section
namespace BGT
open Finset Subgroup Gap Walks Classical
open scoped Pointwise

namespace Diameter

variable {G : Type} [Group G] [Finite G] {m b j E : ℕ}

theorem smaller_quotient {H : Subgroup G} (ne : H ≠ ⊥) (size : Nat.card G < 2^(j+1)) :
    Nat.card (G ⧸ H) < 2^j := by
  have two := LinearLength.double_of_lt (bot_lt_iff_ne_bot.mpr ne)
  rw [Subgroup.card_bot,mul_one] at two
  have e := H.card_mul_index
  rw [index_eq_card] at e
  rw [pow_succ'] at size
  exact lt_of_mul_lt_mul_left
    ((Nat.mul_le_mul_right _ two).trans_lt (e.trans_lt size)) (Nat.zero_le _)

theorem by_size (big : 2 ≤ b) (small : SmallSections G b)
    (cap : Nat.card G < 2^m) (o : Orders G E) (size : Nat.card G < 2^j) :
    Cayley G (j*peelCost b m E) := by
  induction j generalizing G with
  | zero => exact (Nat.not_succ_le_zero _ (pos_of_cap size)).elim
  | succ j ih =>
    by_cases h : Group.IsSolvable G
    · exact Cayley.mono (soluble h cap o) ((le_max_left _ _).trans (Nat.le_mul_of_pos_left _
        (Nat.succ_pos j)))
    intro S s top x
    obtain ⟨H,n,ne,ball⟩ := peel s top big small cap o h
    have sur := QuotientGroup.mk'_surjective H
    have d : Cayley (G ⧸ H) (j*peelCost b m E) := ih (small.image sur) ((Nat.card_le_card_of_surjective _ sur).trans_lt cap)
      (o.image sur) (smaller_quotient ne size)
    obtain ⟨z,hz,mem⟩ := d.cover s top sur x (by rw [top]; trivial)
    rw [QuotientGroup.ker_mk'] at mem
    rw [Nat.succ_mul]
    simpa only [mul_inv_cancel_left] using mem_power hz (ball _ mem)

theorem poly (big : 2 ≤ b) (small : SmallSections G b) (cap : Nat.card G < 2^m)
    (o : Orders G E) : Cayley G ((2*m*b^b*E)^(primCost b+1000)) :=
  Cayley.mono (by_size big small cap o cap) (poly_bound big (pos_of_cap cap) o.pos)

end Diameter

theorem finiteDiameterBound : FiniteDiameterBound := by
  intro G _ _ _ b m E big small cap orders X one inv top
  exact Diameter.poly big small cap orders X ⟨one,inv⟩ top

end BGT
