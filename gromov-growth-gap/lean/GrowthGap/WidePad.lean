module
public import GrowthGap.WideCompression
public import GrowthGap.WideDetector
public import GrowthGap.RelativeAmplification

/-! Find a range where the product and conjugator radii can
both change, with a small increase even after left and right
padding. The base point of this range may be prescribed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
  {D n b p m j k : ℕ}

set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000000

def stride (D : ℕ) := D^110002
def beginPad (D : ℕ) := D^110004
def topPad (D : ℕ) := D^110005
def strip (D : ℕ) := D^110010
def slabRate (n : ℕ) := 2^n*2^n

def spread (S T : Finset G) (b p : ℕ) := Pool S T (b+p) p 1
def padSet (S T : Finset G) (b p : ℕ) := slab S T (b+p) 1 p

namespace Scale
variable (h : Scale n D)
include h

theorem pad_range : beginPad D * 1000^n ≤ topPad D := by
  apply (Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left
    (by simpa only [sq] using h.early_cost) h.dp : 1000^n ≤ D)).trans
  exact (pow_succ D 110004).symm.le

theorem rate_two : 2 ≤ slabRate n :=
  (Nat.le_self_pow h.np.ne' 2).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem rate_bound : slabRate n ^ 1201 ≤ D := by
  rw [slabRate,← pow_add,← pow_mul,h.exp,base,bits]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem stride_room : 60+2*(4*wideHigh D+60)+D ≤ stride D := by
  have b : D ≤ wideHigh D := h.pow (by decide)
  have := h.dlarge
  exact (by omega : 60+2*(4*wideHigh D+60)+D ≤ wideHigh D * 10).trans
    ((Nat.mul_le_mul_left _ (by omega : 10 ≤ D)).trans_eq (pow_succ D 110001).symm)

theorem micro (le : j ≤ slabRate n^1201) : j*stride D ≤ beginPad D :=
  (Nat.mul_le_mul_right _ (le.trans h.rate_bound)).trans
    ((pow_succ' D 110002).symm.le.trans (Nat.pow_le_pow_right h.dp (by decide)))

theorem strip_pad (le : p ≤ topPad D) : 2*p+60 ≤ strip D := by
  have a : D ≤ topPad D := h.pow (by decide)
  have := h.dlarge
  exact (show 2*p+60 ≤ topPad D*3 by omega).trans
    ((Nat.mul_le_mul_left _ (by omega : 3 ≤ D)).trans
      ((pow_succ D 110005).symm.le.trans (Nat.pow_le_pow_right h.dp (by decide))))

theorem hide_pad (le : p ≤ strip D) : 2*60*p ≤ hide D :=
  (Nat.mul_le_mul (by have := h.dlarge; omega : 2*60 ≤ D) le).trans
    ((pow_succ' D 110010).symm.le.trans (Nat.pow_le_pow_right h.dp (by decide)))

theorem long_pad (le : b ≤ D^110012) (cap : p ≤ topPad D) : 2*(b+p)+D ≤ long D := by
  have t := cap.trans (Nat.pow_le_pow_right h.dp (by decide : 110005 ≤ 110012))
  have a := h.pow (by decide : 0 < 110012)
  exact (show 2*(b+p)+D ≤ D^110012*5 by omega).trans
    ((Nat.mul_le_mul_left _ (by have := h.dlarge; omega : 5 ≤ D)).trans
      ((pow_succ D 110012).symm.le.trans (Nat.pow_le_pow_right h.dp (by decide))))

theorem spread_cost : long D * topPad D + 1 ≤ radius D := by
  rw [long,topPad,← pow_add]
  have z : 1 ≤ D^(110015+110005) := pow_pos h.dp _
  apply (show D^(110015+110005)+1 ≤ D^(110015+110005)*2 by omega).trans
  exact (Nat.mul_le_mul_left _ h.dt).trans
    ((pow_succ _ _).symm.le.trans (h.radius_room (by decide)))

end Scale

theorem spread_base (s : Alphabet S) (t : Alphabet T) (b p : ℕ) :
    S ⊆ spread S T b p := by
  intro x hx
  exact mem_mul.mpr ⟨1,one_mem_pow (spin_alpha s t _).unit,x,by rwa [pow_one],one_mul _⟩

theorem Bounded.spread_step (v : Bounded S n D) (t : Alphabet T) (inc : T ⊆ S^D)
    (le : b ≤ D^110012) :
    ∃ p, beginPad D ≤ p ∧ p ≤ topPad D ∧
      (spread S T b (p*1000)).card ≤ 2^n*(spread S T b p).card := by
  have h := v.h
  let f := fun p => (spread S T b p).card
  let l := beginPad D * 1000^n
  have sub := (spin_sub v.s inc (b+l)).trans
    (pow_subset_pow_right v.s.unit (h.long_pad le h.pad_range))
  have cost : spread S T b l ⊆ S^(radius D) := by
    intro x hx
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_mul.mp hx
    exact mem_power_le v.s.unit
      (flatten_le v.s.unit sub (Nat.mul_le_mul_left _ h.pad_range) hu) hw h.spread_cost
  have last : f l ≤ (2^n)^n*f (beginPad D) := by
    rw [← pow_mul,← sq n]
    exact (card_le_card cost).trans (v.relative (spread_base v.s t _ _) le_rfl)
  obtain ⟨p,lo,hi,db⟩ := dilate f h.np (by decide : 0 < 1000) last
  exact ⟨p,lo,(Nat.le_mul_of_pos_right _ (by decide : 0 < 1000)).trans
    (hi.trans h.pad_range),db⟩

theorem Bounded.pad_growth (v : Bounded S n D) (t : Alphabet T)
    (pos : 1 ≤ p) (db : (spread S T b (p*1000)).card ≤ 2^n*(spread S T b p).card)
    (le : m ≤ 2*p) :
    ((padSet S T b m)^200).card ≤ slabRate n * (padSet S T b p).card := by
  have sub : (padSet S T b m)^200 ⊆ Pool S T (b+p*1000) (p*1000) 200 := by
    intro x hx
    have e := slab_product v.s t hx (by omega : 200*1+(b+m) ≤ b+p*1000)
    rw [mul_one] at e
    exact pool_mono v.s t le_rfl (by omega : 2*200*m ≤ p*1000) le_rfl e
  have cap : (S^(200+1)).card ≤ 2^n * (S^1).card := by rw [pow_one]; exact v.pairs
  apply (card_le_card sub).trans
  apply (pad_factor v.s cap _).trans
  rw [slabRate,mul_assoc]
  exact Nat.mul_le_mul_left _ (db.trans (Nat.mul_le_mul_left _
    (card_le_card (slab_base v.s t le_rfl le_rfl))))

end BGT.Gap.Squared
