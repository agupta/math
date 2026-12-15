module
public import GrowthGap.FiniteFragment

/-! A primitive diameter estimate from the unrestricted local order
theorem. No classification of primitive types is used. -/

@[expose] public noncomputable section
namespace BGT
open Finset Subgroup Gap Classical
open scoped Pointwise

namespace Diameter

def primCost (b : ℕ) := (4*b+4)*10^109
def dim (b s : ℕ) := (2*b+2)*(Nat.log 2 s+1)

variable {s b : ℕ}

theorem square_bound {l : ℕ} (p : 0 < l) :
    l+(2*b*l)*(2*b*l) < ((2*b+2)*l)^2 := by
  nlinarith [Nat.zero_le (b*l*l)]

theorem order_bound (s b : ℕ) : s^b ≤ 2^dim b s := by
  let l := Nat.log 2 s+1
  have t : s ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  apply le_trans (Nat.pow_le_pow_left t _)
  rw [← pow_mul,mul_comm l b]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

set_option exponentiation.threshold 1000000000 in
theorem radius_bound (big : 2 ≤ s) (b : ℕ) :
    Squared.radius (Squared.base (dim b s)) ≤ s^primCost b := by
  let l := Nat.log 2 s+1
  have t : 2^l ≤ s^2 := by
    unfold l
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) big
  apply le_trans _ (show (2^l)^((2*b+2)*10^109) ≤ s^primCost b by
    apply le_trans (Nat.pow_le_pow_left t _)
    rw [← pow_mul, primCost,show 2*((2*b+2)*10^109) = (4*b+4)*10^109 by ring])
  unfold Squared.radius Squared.base Squared.bits dim l
  rw [← pow_mul,← pow_mul]
  exact le_of_eq (congrArg ((2:ℕ)^·) (by ring))

variable {G : Type} [Group G] [Finite G] {H : Subgroup G}

theorem primitive_size (max : IsCoatom H) (core : H.normalCore = ⊥)
    (big : 2 ≤ b) (small : SmallSections G b) :
    Nat.card G < 2^((dim b H.index)^2) := by
  have ne : (⊤ : Subgroup G) ≠ ⊥ := fun e => max.1 (top_unique (e.le.trans bot_le))
  obtain ⟨N,a,_⟩ := get_atom (U := (⊤ : Subgroup G)) (N := ⊤)
    ⟨le_rfl,le_normalizer⟩ ne
  letI : N.Normal := normalizer_eq_top_iff.mp (top_unique a.norm)
  have size := transitive_size (a.transitive max core) core
  have out := autos (a.size_primitive max core big small)
  apply lt_of_le_of_lt (size.trans (Nat.mul_le_mul (Nat.lt_pow_succ_log_self
    (by decide : 1 < 2) H.index).le out))
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (square_bound (by omega))

theorem safe_words [DecidableEq G] {X : Finset G} (d : ℕ) (a : Alphabet X) (top : gen X = ⊤)
    (cap : Nat.card G < 2^(d^2)) (o : ∀ y : G, orderOf y ≤ 2^d)
    (R : ℕ) (le : Squared.radius (Squared.base d) ≤ R) (x : G) : x ∈ X^R := by
  apply a.pad _ le
  refine Squared.safe d a ((count _).trans_lt cap) ?_ x (by rw [top]; trivial)
  exact fun y _ => ⟨_,orderOf_pos y,o y,pow_orderOf_eq_one y⟩

end Diameter
open Diameter

theorem primitiveDiameterBound : PrimitiveDiameterBound := by
  intro G _ _ _ b big small H max core X one inv top x
  have a : Alphabet X := ⟨one,inv⟩
  have p := index_two max.1
  have cap := primitive_size max core big small
  have o (y : G) : orderOf y ≤ 2^dim b H.index :=
    ((core_detects H core).orders (by omega) small y).trans (order_bound _ _)
  exact safe_words (dim b H.index) a top cap o (H.index ^ primCost b) (radius_bound p b) x

end BGT
