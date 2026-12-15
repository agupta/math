module
public import GrowthGap.MixedScale

/-! Every nonterminating stage admits balanced weights at one of the
allowed speeds. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks Classical
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {u D n i k : ℕ}
variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}

def ambient (s : Alphabet S) := (Choice.flat (s.power 2)).law

theorem ambient_dom (s : Alphabet S) : (ambient s).dom = S^2 := rfl
theorem ambient_symm (s : Alphabet S) : (ambient s).Symm := (Choice.flat _).sym

theorem blend_dom (s : Alphabet S) (B : Choice T) (i : ℕ) :
    (B.law.blend (ambient s) i).dom = T ∪ S^2 := by
  rw [Law.blend,Law.mix_dom,B.dom,ambient_dom]

theorem blend_alpha (s : Alphabet S) (t : Alphabet T) (B : Choice T) (i : ℕ) :
    Alphabet (B.law.blend (ambient s) i).dom := by
  rw [blend_dom]
  refine ⟨mem_union_left _ t.unit,?_⟩
  intro x hx
  exact mem_union.mpr ((mem_union.mp hx).imp (t.inv _) ((s.power 2).inv _))

namespace Frame
variable (h : Frame u D)
include h

theorem max_window : maxSpeed u D ≤ walkRadius u D :=
  (pow_one _).symm.le.trans (Nat.pow_le_pow_right h.max_pos (by decide : 1 ≤ 8))

theorem window_reach : D^2*walkRadius u D + D^2*walkRadius u D ≤ reach u D := by
  have b := h.big
  have bd := h.u_pow (by decide : 0 < 8)
  have e : 1+2+u^8*8 ≤ u^9 := by
    rw [pow_succ]
    exact (show 1+2+u^8*8 ≤ u^8*9 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  rw [← two_mul,walkRadius,maxSpeed,← pow_mul,reach]
  refine (Nat.mul_le_mul_right _ h.dt).trans ?_
  rw [← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right h.dp
  omega

theorem cutoff_room {V : ℕ} (hi : V ≤ D^(u+2)) :
    2*V+steps u D ≤ walkRadius u D := by
  have b := h.big
  have a := h.large
  have d := h.max_le
  have sq : u+2 ≤ u^8 := (by nlinarith : u+2 ≤ u^2).trans
    (Nat.pow_le_pow_right h.up (by decide))
  have p := h.max_pos
  have v : V ≤ maxSpeed u D := hi.trans (Nat.pow_le_pow_right h.dp sq)
  have z : maxSpeed u D ≤ steps u D := Nat.le_self_pow (by decide : 5 ≠ 0) _
  calc
    _ ≤ 3*steps u D := by omega
    _ ≤ maxSpeed u D * steps u D := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [steps,← pow_succ',walkRadius]; exact Nat.pow_le_pow_right p (by decide)

theorem block_pos (i : ℕ) : 0 < blockSize D i := by
  have := h.dp
  unfold blockSize
  positivity

theorem block_room (hi : i ≤ lastIndex u) :
    blockSize D i*D^1000 ≤ walkRadius u D := by
  calc
    _ ≤ (maxSpeed u D * maxSpeed u D)^2*maxSpeed u D :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul (h.speed_bound hi)
        (h.max_pow (by decide))) _) (h.max_pow (by decide))
    _ ≤ _ := by
      rw [← sq,← pow_mul,← pow_succ,walkRadius]
      exact Nat.pow_le_pow_right h.max_pos (by decide)

theorem block_twice (hi : i ≤ lastIndex u) : 2*blockSize D i ≤ walkRadius u D := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (h.dt.trans (Nat.le_self_pow (by decide : 1000 ≠ 0) _))).trans
    (h.block_room hi)

theorem spin_size (s : Alphabet S) (inc : T ⊆ S^D) : spin S T (span u) ⊆ S^(D^2) := by
  have b := h.large
  have z := h.span_small
  exact (spin_sub s inc _).trans (pow_subset_pow_right s.unit (by nlinarith))

theorem blend_short (s : Alphabet S) (inc : T ⊆ S^(D^2)) (B : Choice T) (i : ℕ) :
    (B.law.blend (ambient s) i).dom ⊆ S^(D^2) := by
  rw [blend_dom]
  exact union_subset inc (pow_subset_pow_right s.unit (h.dt.trans (Nat.le_self_pow (by decide) _)))

theorem activate (v : Ready S u D) (t : Alphabet T) (inc : T ⊆ S^D)
    (bad : ¬FiniteDown (gen T)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (i : ℕ), i < lastIndex u ∧
    ∃ (B : Choice (spin S T (span u)))
      (O : Orbit (B.law.blend (ambient v.alpha) i) ι (walkRadius u D)
        (D*speed i) (precision D i)), O.Balanced (2*blockSize D i) (rate u) D := by
  let s := v.alpha
  let U := spin S T (span u)
  have a : Alphabet U := spin_alpha s t _
  let B := Choice.flat a
  let P := B.law.blend (ambient s) 0
  have alpha : Alphabet P.dom := blend_alpha s a B 0
  have sub : S ⊆ P.dom := fun _ hx =>
    mem_union_right _ (show _ ∈ S^2 from in_power s.unit hx (by decide))
  have bound : P.dom ⊆ S^(D^2) := h.blend_short s (h.spin_size s inc) B _
  obtain ⟨V,lo,hi,db⟩ := v.cutoff
  obtain ⟨x,hx,out⟩ := h.active_word v t bad hi
  obtain ⟨W⟩ := window_exists alpha.unit alpha.inv h.walkRadius_pos
  have sj : 100*((maxSpeed u D/100:ℕ):ℝ) ≤ speed (lastIndex u) := by
    rw [← h.max_real]
    exact_mod_cast Nat.mul_div_le (maxSpeed u D) 100
  have jr : maxSpeed u D/100 ≤ 4*walkRadius u D := by have := h.max_window; omega
  obtain ⟨L⟩ := W.trial s a sub (blend_dom s B _) (ambient_symm s) bound
    ((pow_pos h.dp _).trans_le lo) (h.cutoff_room hi) db h.reg_one h.tol_pos h.tol_one
    h.enough_steps (h.initial_cost lo) sj jr hx out
  obtain ⟨i,hi,A,sel⟩ := L.select h.rate_pos h.slow_rate
  have size := ((card_at s (by decide : 2 ≤ 201)).trans v.base).trans
    (Nat.mul_le_mul_right _ h.growth_le)
  exact ⟨_,_,_,i,hi,L.balanced s h.rate_pos (h.prec_pos i).le h.tol_rate hi
    (h.precise i) sel (by have := h.block_pos i; omega) (h.block_twice hi.le) size
      (by linarith only [h.rlarge])⟩

end Frame
end BGT.Gap
