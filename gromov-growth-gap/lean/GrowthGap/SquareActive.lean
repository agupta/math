module
public import GrowthGap.SquareMixed

/-! Adapt the mixed variational problem to a prescribed escape
test. The active alphabet need not generate an infinite group. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Real
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S T : Finset G} {n D i : ℕ}

set_option exponentiation.threshold 1000000000

namespace Scale
variable (h : Scale n D)
include h

theorem blend_short (s : Alphabet S) (inc : T ⊆ S^(D^2)) (B : Choice T) (i : ℕ) :
    (B.law.blend (ambient s) i).dom ⊆ S^(D^2) := by
  rw [blend_dom]
  exact union_subset inc (pow_subset_pow_right s.unit (h.dt.trans (h.pow (by decide))))

theorem mixed_room (hi : i ≤ endIndex n) :
    2*(blockSize D i+D^500*2^bits n*blockSize D i) ≤ window D := by
  rw [show 2^bits n = D from h.exp.symm,← pow_succ]
  have dp := h.dp
  have b : 1 ≤ D^(500+1) := pow_pos dp _
  have large := h.dlarge
  refine le_trans ?_ (h.block_room hi)
  rw [← one_add_mul,← mul_assoc,mul_comm (blockSize D i)]
  apply Nat.mul_le_mul_right
  apply le_trans (b := D^(500+1)*D)
  · exact (show 2*(1+D^(500+1)) ≤ D^(500+1)*4 by omega).trans
      (Nat.mul_le_mul_left _ (by omega))
  rw [← pow_succ]
  exact Nat.pow_le_pow_right h.dp (by decide)

theorem mixed_drift (i : ℕ) :
    ((D^500*2^bits n:ℕ):ℝ)*sqrt (blockSize D i:ℝ)*precision D i ≤ 1/10^15 := by
  have dp := h.rdp
  have sp := speed_pos i
  rw [show 2^bits n = D from h.exp.symm,← pow_succ,Nat.cast_pow,Frame.block_root,precision]
  field_simp
  calc
    _ ≤ (D:ℝ)^501*D := by gcongr; linarith only [h.rbig]
    _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem mixed_width (i : ℕ) : D*speed i ≤ sqrt (blockSize D i:ℝ)/10^15 := by
  have sp := speed_pos i
  rw [Frame.block_root]
  field_simp
  calc
    _ ≤ (D:ℝ)*D := by gcongr; linarith only [h.rbig]
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem rank_cost : (rank n:ℝ)^6 ≤ D :=
  (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr rn) _).trans (h.rsmall (by decide))

theorem error_active (i : ℕ) {z : ℝ} (b : ((2*blockSize D i:ℕ):ℝ)*z ≤ 145) :
    z ≤ ((2*(rank n:ℝ)^3)⁻¹)^2 * activeError D i^2 := by
  have rp := Nat.cast_pos (α := ℝ) |>.mpr h.rp
  have dp := h.rdp
  have sp := speed_pos i
  have p := h.block_pos i
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < 2*blockSize D i))
  refine b.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,blockReal,activeError]
  field_simp
  calc
    _ ≤ (D:ℝ)*D := mul_le_mul (by linarith only [h.rlarge]) h.rank_cost
      (by positivity) (by positivity)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem error_ambient (i : ℕ) {z : ℝ}
    (b : ((2*blockSize D i:ℕ):ℝ)*z ≤ 96*D*speed i^2) :
    z ≤ ((2*(rank n:ℝ)^3)⁻¹)^2 * ambientError D^2 := by
  have rp := Nat.cast_pos (α := ℝ) |>.mpr h.rp
  have dp := h.rdp
  have sp := speed_pos i
  have p := h.block_pos i
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < 2*blockSize D i))
  refine b.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,blockReal,ambientError]
  field_simp
  calc
    _ ≤ (D:ℝ)*D := mul_le_mul (by linarith only [h.rlarge]) h.rank_cost
      (by positivity) (by positivity)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem low_pos : 0 < low D := pow_pos h.dp _
theorem trial_room {j : ℕ} (far : 100*j ≤ ceiling D) : j ≤ 4*window D := by
  have := h.max_window
  omega

end Scale

theorem Ready.use_trial {P : Law G} {W : Window P ι (window D)} (v : Ready S n D)
    (L : Trial W (ambient v.s) T (endIndex n) (trials D) (regularizer D) (tolerance D)) :
    ∃ (i : ℕ), i < endIndex n ∧
    ∃ (B : Choice T) (O : Orbit (B.law.blend (ambient v.s) i) ι (window D)
        (D*speed i) (precision D i)), O.Controlled (2*blockSize D i) shareRate D := by
  have h := v.h
  have p : 0 < shareRate := by norm_num [shareRate]
  obtain ⟨i,hi,A,sel⟩ := L.select p h.slow_rate
  exact ⟨i,hi,L.triangle_controlled (v.s.power 2) p (h.prec_pos i).le h.tol_rate hi
    (h.precise i) sel (Nat.mul_pos (by decide) (h.block_pos i)) (h.block_twice hi.le) v.pairs
      (by linarith only [h.rlarge])⟩

theorem Ready.make_trial {j V : ℕ} (v : Ready S n D) (t : Alphabet T) (inc : T ⊆ S^(D^2))
    (lo : low D ≤ V) (hi : V ≤ high D) (db : (S^(2*V)).card ≤ D*(S^V).card)
    (far : 100*j ≤ ceiling D) {x : G} (hx : x ∈ T^j) (outside : x ∉ S^(4*V))
    (W : Window ((Choice.flat t).law.blend (ambient v.s) 0) ι (window D)) :
    Nonempty (Trial W (ambient v.s) T (endIndex n) (trials D) (regularizer D) (tolerance D)) := by
  have h := v.h
  let s := v.s
  let B := Choice.flat t
  let P := B.law.blend (ambient s) 0
  have sub : S ⊆ P.dom := fun _ hx =>
    mem_union_right _ (show _ ∈ S^2 from in_power s.unit hx (by decide))
  have bound : P.dom ⊆ S^(D^2) := h.blend_short s inc B _
  have sj : 100*(j:ℝ) ≤ speed (endIndex n) := by
    rw [← h.max_real]
    exact_mod_cast far
  exact W.trial s t sub (blend_dom s B _) (ambient_symm s) bound
    (h.low_pos.trans_le lo) (h.cutoff_room hi) db h.reg_one h.tol_pos h.tol_one
    h.enough_steps (h.initial_cost lo) sj (h.trial_room far) hx outside

theorem some_window {P : Law G} {r : ℕ} (a : Alphabet P.dom) (p : 0 < r) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Nonempty (Window P ι r) :=
  ⟨_,_,_,window_exists a.unit a.inv p⟩

theorem Ready.activate_at {j V : ℕ} (v : Ready S n D) (t : Alphabet T) (inc : T ⊆ S^(D^2))
    (lo : low D ≤ V) (hi : V ≤ high D) (db : (S^(2*V)).card ≤ D*(S^V).card)
    (far : 100*j ≤ ceiling D) {x : G} (hx : x ∈ T^j) (outside : x ∉ S^(4*V)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (i : ℕ), i < endIndex n ∧
    ∃ (B : Choice T) (O : Orbit (B.law.blend (ambient v.s) i) ι (window D)
        (D*speed i) (precision D i)), O.Controlled (2*blockSize D i) shareRate D := by
  have h := v.h
  let s := v.s
  let B := Choice.flat t
  let P := B.law.blend (ambient s) 0
  have alpha : Alphabet P.dom := blend_alpha s t B 0
  obtain ⟨ι,f,d,⟨W⟩⟩ := some_window (P := P) alpha h.window_pos
  obtain ⟨L⟩ := v.make_trial t inc lo hi db far hx outside W
  exact ⟨_,_,_,v.use_trial L⟩

end BGT.Gap.Squared
