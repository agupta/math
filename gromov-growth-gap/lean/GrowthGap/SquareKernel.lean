module
public import GrowthGap.SquareBalls

/-! The rotation kernel at the smaller induction scale. The full
ambient derived tower fits far below D. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S X T : Finset G} {n D i j N d : ℕ} {P : Law G} {A δ ε : ℝ} {O : Orbit P ι N A δ}

set_option exponentiation.threshold 1000000000

structure Kernel (S X : Finset G) (n D : ℕ) : Prop where
  v : Small S n D
  a : Alphabet X
  sub : X ⊆ S^(seed n^2)
  norm : gen S ≤ (Subgroup.normalizer (gen X))
  rep : Reps S (gen X) (radius (base (child n)))

theorem Small.kernel (v : Small S n D) (ih : Safe (child n))
    (sub : S ⊆ P.dom) (Z : Slice O d ε) (rk : Z.Q.rank ≤ rank n)
    (room : 2*D ≤ N) (small : D*ε ≤ 1/1000) :
    ∃ X, Kernel S X n D ∧ ∀ x ∈ X, Z.Near x (1/50) := by
  have h := v.h
  have le : seed n ≤ D := by simpa using h.sd (by decide : 1 ≤ 1000)
  have size := (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left rk 2)).trans_lt h.matrix_budget
  have orders := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left 16 rk)).trans Scale.cyclic_budget
  obtain ⟨X,xs,a,norm,rep,near⟩ := short_rotation Z v.s sub ih (width_le _) size orders
    h.pair_budget h.power_budget h.sq_seed (by omega)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) Z.ep).trans small)
    (v.kernel_cap (le.trans (h.pow (by decide))))
  have bound : 2*n^2+seed n ≤ seed n^2 := by
    have := h.sq_seed
    have := h.seed_big
    nlinarith
  exact ⟨X,⟨v,a,xs.trans (pow_subset_pow_right v.s.unit bound),norm,rep⟩,near⟩

namespace Kernel
variable (c : Kernel S X n D)
include c

theorem le : gen X ≤ gen S := gen_power c.sub

theorem short (hi : i ≤ n+1) : tier S X (n^2) i ⊆ S^(seed n^3) := by
  have h := c.v.h
  apply (tier_size c.v.s c.sub (Nat.pow_le_pow_left h.ns _) i).trans
  apply pow_subset_pow_right c.v.s.unit
  exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) hi).trans h.tier_budget)).trans_eq
    (pow_succ _ 2).symm

theorem tower (hi : i ≤ n+1) : ShortTower S X (S^(D^4)) (n^2) i := by
  have h := c.v.h
  apply ShortTower.build c.v.s c.a c.sub (Nat.pow_le_pow_left h.ns _) c.norm
    (c.v.kernel_cap le_rfl)
  apply (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) hi).trans h.tier_budget)).trans
  rw [← pow_succ]
  exact (h.sd (by decide)).trans (h.pow (by decide))

theorem eq (hi : i ≤ n+1) : gen (tier S X (n^2) i) = derivedAt (gen X) i :=
  (c.tower hi).eq _ le_rfl

theorem normal (hi : i ≤ n+1) : gen S ≤ (Subgroup.normalizer (gen (tier S X (n^2) i))) := by
  rw [c.eq hi]
  exact derivedAt_norm c.norm _

theorem lift (hi : i ≤ n+1) (chain : ShortChain (S^(width D)) (gen (tier S X (n^2) i))) :
    ShortChain (S^(width D)) (gen S) := by
  have h := c.v.h
  have tower : ShortTower S X (S^(width D)) (n^2) i := by
    have t := c.tower hi
    exact ⟨fun j hj => (t.sub _ hj).trans (pow_subset_pow_right c.v.s.unit
      (h.width_room (by decide))),t.eq⟩
  have b : radius (base (child n)) ≤ width D := by
    have le : seed n ≤ D := by simpa using h.sd (by decide : 1 ≤ 1000)
    exact (by have := h.pair_budget; omega : radius (base (child n)) ≤ seed n).trans
      (le.trans (h.pow (by decide)))
  exact (tower.lift chain).cover c.le c.norm
    ((c.rep.base c.v.s c.le).mono (pow_subset_pow_right c.v.s.unit b))

theorem spun_size (hi : i ≤ n+1) (hj : j ≤ D^2) :
    spin S (tier S X (n^2) i) j ⊆ S^(D^3) := by
  have h := c.v.h
  have a : seed n^3 ≤ D^2 := (h.sd (by decide)).trans (h.pow (by decide))
  apply (spin_sub c.v.s (c.short hi) j).trans
  apply pow_subset_pow_right c.v.s.unit
  rw [pow_succ]
  exact (show 2*j+seed n^3 ≤ D^2*3 by omega).trans
    (Nat.mul_le_mul_left _ (by have := h.dlarge; omega))

end Kernel

theorem angle_initial (L : ℕ) : 1/40 ≤ angle L 0 := by
  unfold angle
  have t : 0 ≤ ((L:ℝ)^140)⁻¹ := by positivity
  norm_num
  linarith

theorem angle_final {L : ℕ} (big : 16 ≤ (L:ℝ)) (beats : L^140 ≤ 2^(2^n)) :
    angle L n ≤ ((L:ℝ)^139)⁻¹ := by
  have lp : 0 < (L:ℝ) := by linarith
  have z : (L:ℝ)^140 ≤ (2:ℝ)^(2^n) := by exact_mod_cast beats
  have t : 2*((L:ℝ)^140)⁻¹ ≤ ((L:ℝ)^139)⁻¹ := by field_simp; linarith
  unfold angle
  linarith only [inv_anti₀ (by positivity) z,t,show 0 ≤ ((L:ℝ)^140)⁻¹ by positivity]

theorem Kernel.rotation (c : Kernel S X n D) (sub : S ⊆ P.dom)
    (Z : Slice O d ε) (near : ∀ x ∈ X, Z.Near x (1/50))
    (room : 2*D^3 ≤ N) {L : ℕ} (big : 16 ≤ (L:ℝ))
    (cost : 4*(D:ℝ)^3*ε ≤ ((L:ℝ)^150)⁻¹) (beats : L^140 ≤ 2^(2^n))
    (j : ℕ) (hj : j+n*n^2 ≤ D^2) :
    ∀ x ∈ spin S (tier S X (n^2) n) j, Z.Near x (((L:ℝ)^139)⁻¹) := by
  have h := c.v.h
  have d23 := Nat.pow_le_pow_right h.dp (by decide : 2 ≤ 3)
  have tiny : 4*(D:ℝ)^3*ε ≤ 1/1000 := by
    apply cost.trans
    have lp : 0 < (L:ℝ) := by linarith
    have t := pow_le_pow_right₀ (by linarith : 1 ≤ (L:ℝ)) (by decide : 3 ≤ 150)
    exact (inv_anti₀ (by positivity) t).trans
      ((inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) big 3)).trans (by norm_num))
  have spun (i j) (hi : i ≤ n) (lim : j+i*n^2 ≤ D^2) :
      ∀ x ∈ spin S (tier S X (n^2) i) j, Z.Near x (angle L i) := by
    induction i generalizing j with
    | zero =>
      intro x hx
      obtain ⟨z,hz,g,hg,rfl⟩ := mem_spin.mp hx
      have zg := pow_subset_pow_left sub (c.sub hg)
      have zn := inv_power O.inv (pow_subset_pow_left sub hz)
      have kn : seed n^2 ≤ D^3 := (h.sd (by decide)).trans (h.pow (by decide))
      have e := Z.near_conj (by omega : j ≤ N) (O.pad zg (by omega)) zn
        (mem_power_le O.unit zg zn (by omega)) (near g hg) (by norm_num)
      rw [inv_inv,← mul_assoc] at e
      apply Z.near_mono e
      apply le_trans _ (angle_initial L)
      have q : (j:ℝ) ≤ (D:ℝ)^3 := by exact_mod_cast show j ≤ D^3 by omega
      linarith only [tiny,mul_le_mul_of_nonneg_right q Z.ep,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) j) Z.ep]
    | succ i ih =>
      rw [Nat.succ_mul] at lim
      intro x hx
      obtain ⟨u,hu,v,hv,rfl⟩ := spun_tier c.v.s hx
      have inc := (c.spun_size (by omega : i ≤ n+1) (by omega : j+n^2 ≤ D^2)).trans
        (pow_subset_pow_left sub)
      have rot := ih (j+n^2) (by omega) (by omega)
      simp only [twist,inv_one,mul_one,one_mul]
      apply Z.near_mono (Z.near_bracket room (inc hu) (inc hv) (rot _ hu) (rot _ hv)
        (angle_nonneg _ _))
      rw [Nat.cast_pow]
      exact (add_le_add le_rfl cost).trans (angle_step big _)
  exact fun _ hx => Z.near_mono (spun n j le_rfl hj _ hx) (angle_final big beats)

end BGT.Gap.Squared
