module
public import GrowthGap.SquareUniform

/-! Initial descent in a fixed alphabet. The separated words still
distinguish suffixes made from the subsequent conjugated generators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P : Law G} {S T X : Finset G} {n D L : ℕ}

set_option exponentiation.threshold 1000000000

structure Entry (S T : Finset G) (n D : ℕ) : Prop where
  alpha : Alphabet T
  sub : T ⊆ S^(seed n^3)
  norm : gen S ≤ (Subgroup.normalizer (gen T))
  lift : ShortChain (S^(width D)) (gen T) → ShortChain (S^(width D)) (gen S)
  sep : ∃ quiet, Separates S (restart D) quiet ∧ ∀ x ∈ spin S T D, quiet x

namespace Scale
variable (h : Scale n D)
include h

theorem restart_le : D ≤ restart D := h.pow (by decide)
theorem restart_big : 10^40 ≤ restart D := h.dlarge.trans h.restart_le
theorem restart_size : (restart D)^16000 ≤ width D := by
  rw [restart,← pow_mul]
  exact h.width_room (by decide)

theorem spin_room : D+n^2+n*n^2 ≤ D^2 := by
  have x : n*n^2 ≤ D := by rw [← pow_succ']; exact h.small (by decide)
  have := h.sq_le
  have := h.dlarge
  nlinarith

theorem restart_tiny (e : L = restart D) : D*(((L:ℝ)^200)⁻¹) ≤ 1/1000 ∧
    4*(D:ℝ)^3*(((L:ℝ)^200)⁻¹) ≤ ((L:ℝ)^150)⁻¹ := by
  have dl : (D:ℝ) ≤ L := by exact_mod_cast h.restart_le.trans_eq e.symm
  have lo : 10^40 ≤ (L:ℝ) := h.rbig.trans dl
  have lp : 0 < (L:ℝ) := by linarith
  have one : 1 ≤ (L:ℝ) := by linarith
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact (mul_le_mul dl (by linarith : 1000 ≤ (L:ℝ)) (by norm_num) lp.le).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ one (by decide)))
  field_simp
  calc
    _ ≤ (L:ℝ)*L^3 := by gcongr; linarith
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ one (by decide)

theorem restart_beats : (restart D)^140 ≤ 2^(2^n) := by
  rw [restart,← pow_mul]
  exact (Nat.pow_le_pow_right h.dp (by decide : 16000*140 ≤ 3000000)).trans h.angle_budget

end Scale

theorem quiet_bracket (lo : 1048576 ≤ (L:ℝ))
    {O : Orbit P ι (L^1201) L (((L:ℝ)^5000)⁻¹)} (Z : Slice O (n^6) (((L:ℝ)^200)⁻¹))
    {x y : G} (hx : x ∈ P.dom^L) (hy : y ∈ P.dom^L)
    (nx : Z.Near x (((L:ℝ)^139)⁻¹)) (ny : Z.Near y (((L:ℝ)^139)⁻¹)) :
    Z.Quiet (twist x y 1) := by
  have lp : 0 < L := by exact_mod_cast (show 0 < (L:ℝ) by linarith)
  have one : 1 ≤ (L:ℝ) := by linarith
  have room : 4*L ≤ L^32 := (Nat.mul_le_mul_right L (by exact_mod_cast
    (show 4 ≤ (L:ℝ) by linarith))).trans ((sq _).symm.le.trans
      (Nat.pow_le_pow_right lp (by decide)))
  have cap := Nat.pow_le_pow_right lp (by decide : 32 ≤ 1201)
  have b := mem_power (inv_power O.inv (mem_power hy hx)) (mem_power hx hy)
  have f : ((L:ℝ)^139)⁻¹ ≤ ((L:ℝ)^120)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by decide))
  have a := Z.d_bracket cap (O.pad hx (by omega)) (O.pad hy (by omega))
    (O.pad (mem_power hy hx) (by omega)) (O.pad b (by omega))
    (Z.near_mono nx f) (Z.near_mono ny f) (by positivity)
  rw [distortion_cost (by linarith)] at a
  unfold Slice.Quiet
  simp only [twist,inv_one,one_mul,mul_one]
  refine a.trans (le_trans ?_ (final_cost lo))
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem initial_entry (v : Small S n D) (ih : Safe (child n)) (e : L = restart D)
    (dom : P.dom = S) {O : Orbit P ι (L^1201) L (((L:ℝ)^5000)⁻¹)}
    (Z : Slice O (n^6) (((L:ℝ)^200)⁻¹)) (rk : Z.Q.rank ≤ rank n) :
    ∃ T, Entry S T n D := by
  have h := v.h
  have dl := h.restart_le.trans_eq e.symm
  have ul := h.nd.trans dl
  have lo : 1048576 ≤ (L:ℝ) := by
    exact_mod_cast (show 1048576 ≤ L by have := h.large; omega)
  have sub : S ⊆ P.dom := dom.ge
  have b : D^3 ≤ L := (Nat.pow_le_pow_right h.dp
    (by decide : 3 ≤ 16000)).trans_eq e.symm
  have room : 2*D^3 ≤ L^1201 :=
    (Nat.mul_le_mul (h.dt.trans dl) b).trans
      ((sq _).symm.le.trans (Nat.pow_le_pow_right (h.dp.trans_le dl) (by decide)))
  have z := h.restart_tiny e
  obtain ⟨X,c,near⟩ := v.kernel ih sub Z rk (by have := h.pow (by decide : 0 < 3); omega) z.1
  let T := tier S X (n^2) (n+1)
  refine ⟨T,⟨tier_alpha v.s c.a _ _,c.short le_rfl,c.normal le_rfl,c.lift le_rfl,
    Z.Quiet,?_,?_⟩⟩
  · rw [← dom,← e]
    exact Z.separated_path (by have := h.large; omega) ul
  intro x hx
  obtain ⟨y,hy,w,hw,rfl⟩ := spun_tier v.s hx
  have spin := h.spin_room
  have inc := (c.spun_size (by omega : n ≤ n+1) (by omega : D+n^2 ≤ D^2)).trans
    ((pow_subset_pow_left sub).trans (pow_subset_pow_right O.unit b))
  have beats : L^140 ≤ 2^(2^n) := by rw [e]; exact h.restart_beats
  have small := c.rotation sub Z near room (L := L) (by linarith) z.2 beats _ spin
  exact quiet_bracket lo Z (inc hy) (inc hw) (small _ hy) (small _ hw)

end BGT.Gap.Squared
