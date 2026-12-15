module
public import GrowthGap.PairGood

/-! Follow a single group state by the update x⁻¹ g y. The gain
measures the change before the final rotation by x⁻¹. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S : Finset G} {P : Law G} {N n d : ℕ} {A δ ε : ℝ} {O : Orbit P ι N A δ}
  {g : G} {p : G × G}

def update (g : G) (p : G × G) := p.1⁻¹*(g*p.2)

structure Inside (S : Finset G) (N : ℕ) (g : G) (p : G × G) : Prop where
  left : p.1 ∈ S^N
  right : p.2 ∈ S^N
  start : g ∈ S^N
  mid : g*p.2 ∈ S^N
  finish : update g p ∈ S^N

theorem Motion.update_le (F : Motion S ι N) (loc : Inside S N g p) :
    F.q (update g p) ≤ F.q g + F.q p.1 + F.q p.2 := by
  apply (F.subadd (inv_power F.inv loc.left) loc.mid).trans
  rw [F.inv_q loc.left]
  linarith only [F.subadd loc.start loc.right]

namespace Slice
variable (Z : Slice O d ε)

theorem score_update (loc : Inside P.dom N g p) :
    |Z.d (update g p) - len (Z.c g + Z.inc g p)| ≤ Z.flux p.1 * O.q (update g p) := by
  have t := Z.quotient loc.left loc.finish
  have e : Z.c g + Z.inc g p = Z.c (g*p.2)-Z.c p.1 := by
    rw [inc,mulVec_sub,← Z.c_diff (O.pad loc.start (by omega)) (O.pad loc.right (by omega))]
    unfold c
    abel
  rw [e]
  exact t

theorem update_near (loc : Inside P.dom N g p) {a b : ℝ}
    (pair : Z.Aligned p.1 p.2 b) (near : Z.Near g a) (ap : 0 ≤ a) :
    Z.Near (update g p) (a+b+2*Z.flux p.2) :=
  Z.sandwich_near loc.left loc.right loc.start loc.mid pair near ap

theorem update_dist (loc : Inside P.dom N g p) {a : ℝ}
    (near : Z.Near g a) (ap : 0 ≤ a) :
    Z.d (update g p) ≤ Z.d g + Z.sep p.1 p.2 + (Z.flux g+a)*O.q p.2 +
      Z.flux p.1*O.q (update g p) := by
  have u := Z.affine_near loc.start loc.right near ap
  have b := len_chain (Z.c (g*p.2)) (Z.c g+Z.c p.2) (Z.c p.1)
  have f := len_chain (Z.c g+Z.c p.2) (Z.c p.2) (Z.c p.1)
  rw [add_sub_cancel_right,len_comm (Z.c p.2)] at f
  have t := (abs_le.mp (Z.quotient loc.left loc.finish)).2
  unfold update Slice.d sep at *
  linarith only [t,b,f,u]

theorem update_upper (loc : Inside P.dom N g p) :
    Z.d (update g p) ≤ Z.d g + (O.q p.1 + O.q p.2) + Z.flux p.1*O.q (update g p) := by
  have b := (abs_le.mp (Z.score_update loc)).2
  exact (sub_le_iff_le_add'.mp b).trans
    (add_le_add ((len_add _ _).trans (add_le_add le_rfl (Z.inc_size g p))) le_rfl)

end Slice
end BGT.Walks

namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D n : ℕ} {g : G} {p : G × G}

theorem update_mem (s : Alphabet S) (hg : g ∈ S^(pathRadius u D n))
    (a : p.1 ∈ S^(pairRadius u D)) (b : p.2 ∈ S^(pairRadius u D)) :
    update g p ∈ S^(pathRadius u D (n+1)) :=
  mem_power_le s.unit (inv_power s.inv a) (mem_power hg b) (by unfold pathRadius; ring_nf; omega)

theorem MixedDetector.local_update (H : MixedDetector S u D)
    (le : n < D^270) (hg : g ∈ S^(pathRadius u D n))
    (a : p.1 ∈ S^(pairRadius u D)) (b : p.2 ∈ S^(pairRadius u D)) :
    Inside H.P.dom (u.window D) g p := by
  have first := H.h.pair_inside.trans H.h.digits_inside
  have last := (H.h.path_inside le).trans H.h.digits_inside
  have l : pathRadius u D n + pairRadius u D ≤ pathRadius u D (n+1) := by
    unfold pathRadius; rw [Nat.mul_succ]; omega
  exact ⟨H.here a first,H.here b first,H.here hg
    ((H.h.path_inside le.le).trans H.h.digits_inside),
    H.here (mem_power hg b) (l.trans last),H.here (update_mem H.s hg a b) last⟩

end BGT.Gap
