module
public import GrowthGap.CosetDiscrepancy

/-! The maximum increment over all initial points gives a subadditive
length. Under conjugation this length expands by a factor at least three. -/

@[expose] public noncomputable section
namespace BGT.Gap.AffineGain
open Classical Finset
variable {G : Type} [Group G] {H : Subgroup G} {g x y : G}

variable (w : AffineGain H g)

def length (x : G) : ℝ := w.R.sup' ⟨1,w.one⟩ (fun t => ‖w.f (t*x) - w.f t‖)

theorem realize (x : G) : ∃ t ∈ H, w.length x = ‖w.f (t*x) - w.f t‖ := by
  obtain ⟨t,ht,eq⟩ := exists_mem_eq_sup' (show w.R.Nonempty from ⟨1,w.one⟩) (fun t => ‖w.f (t*x) - w.f t‖)
  exact ⟨t,w.inc _ ht,eq⟩

theorem measure (hx : x ∈ H) (hy : y ∈ H) : ‖w.f (x*y) - w.f x‖ ≤ w.length y := by
  obtain ⟨t,ht,e⟩ := w.reps x hx
  rw [e y hy]
  exact le_sup' (fun t => ‖w.f (t*y) - w.f t‖) ht

theorem nonneg (x : G) : 0 ≤ w.length x := by
  obtain ⟨t,_,e⟩ := w.realize x
  rw [e]
  exact norm_nonneg _

theorem unit : w.length 1 = 0 := by
  obtain ⟨t,_,e⟩ := w.realize 1
  simpa using e

theorem positive : ∃ x ∈ H, 0 < w.length x := by
  obtain ⟨x,hx,ne⟩ := w.active
  refine ⟨x,hx,lt_of_lt_of_le ?_ (w.measure H.one_mem hx)⟩
  rw [one_mul]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr ne)

theorem triangle (hx : x ∈ H) (hy : y ∈ H) :
    w.length (x*y) ≤ w.length x + w.length y := by
  obtain ⟨t,ht,e⟩ := w.realize (x*y)
  rw [e,← mul_assoc,add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (w.f (t*x)) _).trans
    (add_le_add (w.measure (H.mul_mem ht hx) hy) (w.measure ht hx))

theorem reverse (hx : x ∈ H) : w.length x⁻¹ ≤ w.length x := by
  obtain ⟨t,ht,e⟩ := w.realize x⁻¹
  have b := w.measure (H.mul_mem ht (H.inv_mem hx)) hx
  rw [inv_mul_cancel_right,norm_sub_rev] at b
  rw [e]
  exact b

theorem grow (norm : g ∈ (Subgroup.normalizer H)) (hx : x ∈ H) :
    3 * w.length x ≤ w.length (MulAut.conj g x) := by
  obtain ⟨t,ht,e⟩ := w.realize x
  have b := w.measure (conjugate_mem norm ht) (conjugate_mem norm hx)
  change ‖w.f (MulAut.conj g t * MulAut.conj g x) - w.f (MulAut.conj g t)‖ ≤ _ at b
  rw [← map_mul,w.scale _ (H.mul_mem ht hx),w.scale _ ht,← mul_sub,norm_mul,← e] at b
  exact (mul_le_mul_of_nonneg_right w.gain.le (w.nonneg _)).trans b

theorem extreme [DecidableEq G] {B : Finset G} (b : Alphabet B) (genB : gen B = H) :
    ∃ x ∈ B, 0 < w.length x ∧ ∀ y ∈ B, w.length y ≤ w.length x := by
  obtain ⟨x,hx,max⟩ := exists_max_image B w.length ⟨1,b.unit⟩
  refine ⟨x,hx,?_,max⟩
  by_contra! h
  obtain ⟨u,hu,pos⟩ := w.positive
  apply pos.not_ge
  have m : u ∈ gen B := genB.symm ▸ hu
  refine b.induction_left (p := fun v => v ∈ H → w.length v ≤ 0)
    (fun _ => w.unit.le) ?_ m hu
  intro y hy t ih mem
  have yy : y ∈ H := genB ▸ letter hy
  have tt := (H.mul_mem_cancel_left yy).mp mem
  exact (w.triangle yy tt).trans (add_nonpos ((max _ hy).trans h) (ih tt))

end BGT.Gap.AffineGain
