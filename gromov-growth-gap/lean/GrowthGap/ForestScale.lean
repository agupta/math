module
public import GrowthGap.ForestCore

/-! A polynomial budget, uniform in the number of kernels. -/

@[expose] public section
namespace BGT.Forest

def height (m : ℕ) := Nat.log 2 m + 1
def base (D : ℕ) := (2*D)^2
def width (D : ℕ) := (2*D)^250
def radius (D : ℕ) := (2*D)^300
def root (m D : ℕ) := base D * 8^height m

structure Budget (m D : ℕ) : Prop where
  pos : 1 ≤ m
  le : m ≤ D

variable {m D : ℕ}

namespace Budget
variable (b : Budget m D)
include b

theorem dp : 1 ≤ D := b.pos.trans b.le

theorem pow {i j : ℕ} (le : i ≤ j) : (2*D)^i ≤ (2*D)^j :=
  Nat.pow_le_pow_right (by have := b.dp; omega) le

theorem two {k : ℕ} (le : 1 ≤ k) : 2*D ≤ (2*D)^k := by
  simpa only [pow_one] using b.pow le

theorem lo : 2*D+1 ≤ base D := by
  have := b.dp
  unfold base
  nlinarith

theorem min : m ≤ base D := by have := b.lo; have := b.le; omega

theorem exp : 8^height m ≤ (2*D)^3 := by
  have h := Nat.pow_log_le_self 2 (show m ≠ 0 by have := b.pos; omega)
  rw [show (8:ℕ) = 2^3 by decide,← pow_mul,mul_comm 3,pow_mul,height,pow_succ' 2 (Nat.log 2 m)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (h.trans b.le)) _

theorem root_le : root m D ≤ (2*D)^5 := by
  have t := Nat.mul_le_mul_left (base D) b.exp
  unfold base at t
  rw [← pow_add] at t
  exact t

theorem fit : Fits (width D) D (root m D) (height m) := by
  have eight : 8 ≤ (2*D)^3 :=
    Nat.pow_le_pow_left (by have := b.dp; omega : 2 ≤ 2*D) 3
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul eight b.root_le)
    b.exp) b.lo)
  unfold base width
  rw [← pow_add,← pow_add,← pow_add]
  exact b.pow (by decide)

theorem spin : (2*m+width D)*m+width D ≤ radius D := by
  have size := b.two (by decide : 1 ≤ 250)
  have mD := b.le
  have w : 2*m ≤ width D := by unfold width; omega
  have lean : 2*m+width D ≤ (2*D)^251 := by
    rw [pow_succ,width]
    exact (by have := b.dp; unfold width at w; nlinarith)
  have d := Nat.mul_le_mul lean (by omega : m ≤ 2*D)
  rw [← pow_succ,show (251:ℕ)+1 = 252 by decide] at d
  have up : width D ≤ (2*D)^252 := b.pow (by decide)
  apply le_trans _ (b.pow (by decide : 253 ≤ 300))
  rw [pow_succ]
  have l := Nat.mul_le_mul_left ((2*D)^252) (by have := b.dp; omega : 2 ≤ 2*D)
  omega

theorem series : 100*width D*m^3 ≤ radius D := by
  have h : 100 ≤ (2*D)^7 :=
    le_trans (by decide : 100 ≤ 2^7)
      (Nat.pow_le_pow_left (by have := b.dp; omega : 2 ≤ 2*D) 7)
  have t : m ≤ 2*D := by have := b.le; omega
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right (width D) h) (Nat.pow_le_pow_left t 3))
  unfold width
  rw [← pow_add,← pow_add]
  exact b.pow (by decide)

theorem intrinsic : root m D * Layers.radius m ≤ radius D := by
  apply le_trans (Nat.mul_le_mul b.root_le
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 b.le) 256))
  rw [← pow_add]
  exact b.pow (by decide)

theorem bottom : root m D * Layers.length m ≤ width D := by
  apply le_trans (Nat.mul_le_mul b.root_le
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 b.le) 241))
  rw [← pow_add]
  exact b.pow (by decide)

end Budget
end BGT.Forest
