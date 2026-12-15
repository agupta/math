module
public import GrowthGap.DetectorPlan

/-! Spectral output available at every active stage. The speed and all
coordinate spaces are allowed to depend on the stage. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {u D i : ℕ} {S T : Finset G} {R : Law G}

def ambientError (D : ℕ) := ((D:ℝ)^8000)⁻¹
def activeError (D i : ℕ) := (speed i*(D:ℝ)^8000)⁻¹

namespace Frame
variable (h : Frame u D)
include h

theorem error_active (i : ℕ) {z : ℝ} (b : ((2*blockSize D i:ℕ):ℝ)*z ≤ 145) :
    z ≤ ((2*((u^400:ℕ):ℝ)^3)⁻¹)^2 * activeError D i^2 := by
  have up := h.rup
  have dp := h.rdp
  have sp := speed_pos i
  have p := h.block_pos i
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < 2*blockSize D i))
  refine b.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,blockReal,Nat.cast_pow,activeError]
  field_simp
  calc
    _ ≤ (D:ℝ)*D := mul_le_mul (by linarith only [h.rlarge]) (h.rsmall (by decide))
      (by positivity) (by positivity)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem error_ambient (i : ℕ) {z : ℝ}
    (b : ((2*blockSize D i:ℕ):ℝ)*z ≤ 96*D*speed i^2) :
    z ≤ ((2*((u^400:ℕ):ℝ)^3)⁻¹)^2 * ambientError D^2 := by
  have up := h.rup
  have dp := h.rdp
  have sp := speed_pos i
  have p := h.block_pos i
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < 2*blockSize D i))
  refine b.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,blockReal,Nat.cast_pow,ambientError]
  field_simp
  calc
    _ ≤ (D:ℝ)*D := mul_le_mul (by linarith only [h.rlarge]) (h.rsmall (by decide))
      (by positivity) (by positivity)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem mixed_fine (v : Ready S u D) (hi : i ≤ lastIndex u)
    (sym : R.Symm) (sub : R.dom ⊆ S^(D^2))
    (O : Orbit (R.blend (ambient v.alpha) i) ι (walkRadius u D)
      (D*speed i) (precision D i)) (bal : O.Balanced (2*blockSize D i) (rate u) D) :
    Nonempty (Fine O R (u^400) (ambientError D) (activeError D i)) := by
  have a : 145 ≤ 96*D*speed i^2 := by
    have q := mul_le_mul_of_nonneg_left (one_le_pow₀ (speed_ge i) (n := 2)) h.rdp.le
    linarith only [q,h.rlarge]
  apply O.fine (Law.blend_dominated _ _ _) (h.block_twice hi) (pow_pos h.up _)
    (h.hit_high v hi sym sub O bal) (by unfold ambientError; positivity)
  · intro s hs
    apply h.error_ambient i
    apply (O.score_err _ _).trans
    rcases mem_union.mp hs with e|e
    · exact (bal.active s e).trans a
    exact bal.ambient _ e
  intro s hs
  exact h.error_active i ((O.score_err _ _).trans (bal.active s hs))

end Frame

structure MixedDetector (S : Finset G) (u : Plan) (D : ℕ) where
  h : Sized u D
  s : Alphabet S
  B : Finset G
  alpha : Alphabet B
  R : Choice B
  i : ℕ
  index : i < u.bits*u.bands
  dim : Type
  [fin : Fintype dim]
  [dec : DecidableEq dim]
  O : Orbit (R.law.blend (ambient s) i) dim (u.window D)
    (D*speed i) (precision D i)
  lazy : R.law.Lazy
  short : ∀ s ∈ B, O.q s ≤ 13
  Z : Fine O R.law (u.size^400) (ambientError D) (activeError D i)

attribute [instance] MixedDetector.fin MixedDetector.dec

theorem Frame.detector (h : Frame u D) (v : Ready S u D) (t : Alphabet T)
    (inc : T ⊆ S^D) (bad : ¬FiniteDown (gen T)) :
    ∃ Z : MixedDetector S (relativePlan u) D, Z.B = spin S T (span u) := by
  obtain ⟨ι,f,d,i,hi,B,O,b⟩ := h.activate v t inc bad
  have sub : B.law.dom ⊆ S^(D^2) := by rw [B.dom]; exact h.spin_size v.alpha inc
  obtain ⟨Z⟩ := h.mixed_fine v hi.le B.sym sub O b
  refine ⟨⟨h.sized,v.alpha,_,spin_alpha v.alpha t _,B,i,hi,ι,O,b.lazy,?_,Z⟩,rfl⟩
  intro s hs
  have a := b.active s (by rwa [B.dom])
  exact le_of_sq_le_sq ((O.score_q _ _).trans (a.trans (by norm_num))) (by norm_num)

namespace MixedDetector
theorem frame (M : MixedDetector S (relativePlan u) D) : Frame u D :=
  ⟨M.h.big,M.h.exp⟩

variable {p : Plan} (M : MixedDetector S p D)

def P := M.R.law.blend (ambient M.s) M.i
def a := speed M.i
def Q := M.Z.Q
def q := M.O.q
def d := M.Z.d

theorem ap : 0 < M.a := speed_pos _
theorem a1 : 1 ≤ M.a := speed_ge _
theorem upper : M.a ≤ (p.peak D:ℝ) := M.h.speed_real M.index.le

theorem dom : M.P.dom = M.B ∪ S^2 := blend_dom M.s M.R M.i
theorem active : M.B ⊆ M.P.dom := by rw [M.dom]; exact subset_union_left
theorem base : S ⊆ M.P.dom := by
  rw [M.dom]
  exact fun _ hx => mem_union_right _ (in_power M.s.unit hx (by decide))

theorem active_short {s : G} (hs : s ∈ M.B) : M.O.q s ≤ 13 := M.short _ hs

theorem energy : 1 ≤ ((p.size:ℝ)^400)^2 * M.R.law.avg (fun s => M.Z.d s ^ 2) := by
  rw [← Nat.cast_pow]
  exact M.Z.active_energy

end MixedDetector
end BGT.Gap
