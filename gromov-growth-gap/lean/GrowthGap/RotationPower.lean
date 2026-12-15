module
public import GrowthGap.RotationPacking
public import GrowthGap.GapAbelian

/-! Local rotations as compressions. Their powers approximate the
compressions along a cyclic word, within the original word window. -/

@[expose] public noncomputable section
namespace BGT.Walks.Slice
open Matrix Spectral Module Gap
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P : Law G} {N D r m n : ℕ} {A δ ε : ℝ} {O : Orbit P ι N A δ}
  (Z : Slice O D ε) {x y : G}

abbrev space := LinearMap.range (Matrix.toEuclideanLin Z.Q)

theorem dim_space : finrank ℝ Z.space = Z.Q.rank := by
  unfold space Matrix.toEuclideanLin
  rw [Matrix.toLpLin_eq_toLin]
  exact (Z.Q.rank_eq_finrank_range_toLin _ _).symm

def out (v : Z.space) : ι → ℝ := v.val.ofLp

theorem out_len (v : Z.space) : len (Z.out v) = ‖v‖ := by
  change _ = ‖v.val‖
  simp only [EuclideanSpace.norm_eq,len,normSq,out,Real.norm_eq_abs,sq_abs]

theorem out_fixed (v : Z.space) : Z.Fixed (Z.out v) := by
  obtain ⟨v,u,rfl⟩ := v
  exact Z.fixed u.ofLp

theorem out_onto (v : ι → ℝ) (hv : Z.Fixed v) : ∃ w : Z.space, Z.out w = v :=
  ⟨⟨Matrix.toEuclideanLin Z.Q (WithLp.toLp 2 v),_,rfl⟩,hv⟩

def compress (x : G) : Z.space →L[ℝ] Z.space :=
  LinearMap.toContinuousLinearMap ((Matrix.toEuclideanLin Z.Q).rangeRestrict.comp
    ((Matrix.toEuclideanLin (O.U x)).comp Z.space.subtype))

theorem out_compress (x : G) (v : Z.space) :
    Z.out (Z.compress x v) = Z.Q *ᵥ O.U x *ᵥ Z.out v := rfl

theorem compress_norm (x : G) : ‖Z.compress x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul,← Z.out_len,← Z.out_len,Z.out_compress]
  exact (Z.shrink _).trans_eq (O.isometry _ _)

theorem close_near (hx : x ∈ P.dom^N) (hy : y ∈ P.dom^N)
    (F H : Z.space →L[ℝ] Z.space)
    (a : ∀ w, len (O.U x *ᵥ Z.out w - Z.out (F w)) ≤ 1/1000*‖w‖)
    (b : ∀ w, len (O.U y *ᵥ Z.out w - Z.out (H w)) ≤ 1/1000*‖w‖)
    (close : ‖F-H‖ ≤ 1/1000) : Z.Near (x⁻¹*y) (1/100) := by
  apply Z.near_pair hx hy
  intro v hv
  obtain ⟨w,rfl⟩ := Z.out_onto v hv
  have c := (F-H).le_of_opNorm_le close w
  rw [← Z.out_len] at c
  change len (Z.out (F w) - Z.out (H w)) ≤ _ at c
  apply (len_chain _ (Z.out (F w)) _).trans
  apply (add_le_add (a w) (len_chain _ (Z.out (H w)) _)).trans
  rw [len_comm (Z.out (H w)),Z.out_len w]
  linarith only [c,b w,norm_nonneg w]

theorem compress_near (hn : n ≤ N) (hx : x ∈ P.dom^n) (hy : y ∈ P.dom^n)
    (small : n*ε ≤ 1/1000) (close : ‖Z.compress x-Z.compress y‖ ≤ 1/1000) :
    Z.Near (x⁻¹*y) (1/100) := by
  have approx {s} (hs : s ∈ P.dom^n) (w : Z.space) :
      len (O.U s *ᵥ Z.out w - Z.out (Z.compress s w)) ≤ 1/1000*‖w‖ := by
    rw [Z.out_compress]
    exact (Z.leak hn hs (Z.out_fixed w)).trans
      ((mul_le_mul_of_nonneg_right small (len_nn _)).trans_eq (by rw [Z.out_len]))
  exact Z.close_near (O.pad hx hn) (O.pad hy hn) _ _ (approx hx) (approx hy) close

theorem power_leak (hx : x ∈ P.dom^n) (hn : n ≤ N) {i : ℕ} (hi : n*i ≤ N)
    (v : Z.space) :
    len (O.U (x^i) *ᵥ Z.out v - Z.out (((Z.compress x)^i) v)) ≤ (n:ℝ)*i*ε*‖v‖ := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero,(Z.valid_of_fixed (Z.out_fixed v)).1]
    simp
  | succ i ih =>
    rw [Nat.mul_succ] at hi
    have xi := O.pad (repeated hx i) (j := N) (by omega)
    rw [pow_succ',pow_succ',mul_apply_eq_comp,
      (Z.valid_of_fixed (Z.out_fixed v)).2 _ (O.pad hx hn) _ xi]
    let w := ((Z.compress x)^i) v
    apply (len_chain _ (O.U x *ᵥ Z.out w) _).trans
    rw [← mulVec_sub,O.isometry,Z.out_compress]
    have a := Z.leak hn hx (Z.out_fixed w)
    have b : ‖w‖ ≤ ‖v‖ := by
      simpa using ((Z.compress x)^i).le_of_opNorm_le
        (contraction_power _ (Z.compress_norm x) i) v
    rw [Z.out_len] at a
    refine (add_le_add (ih (by omega)) (a.trans (mul_le_mul_of_nonneg_left b
      (mul_nonneg (Nat.cast_nonneg _) Z.ep)))).trans_eq ?_
    push_cast
    ring

theorem near_power (hx : x ∈ P.dom^n) (hn : n ≤ N)
    (room : n*m ≤ N) (small : (n:ℝ)*m*ε ≤ 1/1000)
    (budget : 2^(16*Z.Q.rank) ≤ m) :
    ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ Z.Near (x^p) (1/100) := by
  rw [← Z.dim_space] at budget
  obtain ⟨i,j,lt,le,c⟩ := close_powers _ (Z.compress_norm x) budget
  have powmem (k) (hk : k ≤ m) : x^k ∈ P.dom^N :=
    O.pad (repeated hx k) ((Nat.mul_le_mul_left _ hk).trans room)
  have approx (k) (hk : k ≤ m) (v : Z.space) :
      len (O.U (x^k) *ᵥ Z.out v - Z.out (((Z.compress x)^k) v)) ≤ 1/1000*‖v‖ := by
    apply (Z.power_leak hx hn ((Nat.mul_le_mul_left _ hk).trans room) v).trans
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)) Z.ep).trans small)
        (norm_nonneg _)
  have e := Z.close_near (powmem i (by omega)) (powmem j le) _ _ (approx _ (by omega))
    (approx _ le) c
  refine ⟨j-i,by omega,by omega,?_⟩
  rwa [show x^(j-i) = (x^i)⁻¹*x^j by
    rw [eq_inv_mul_iff_mul_eq,← pow_add,Nat.add_sub_of_le lt.le]]

/-- A quotient which kills small rotations has a small ball. The
cardinality estimate is independent of the ambient alphabet size. -/
theorem compressed_card {I : Type} [DecidableEq I] {S : Finset G}
    (hn : n ≤ N) (sub : S ⊆ P.dom^n) (small : n*ε ≤ 1/1000) (f : G → I)
    (kill : ∀ x ∈ S, ∀ y ∈ S, Z.Near (x⁻¹*y) (1/100) → f x = f y) :
    (S.image f).card ≤ 2^(16*Z.Q.rank^2) := by
  let V := S.image f
  have pick (i : ↥V) : ∃ t ∈ S, f t = i.val := Finset.mem_image.mp i.property
  choose v hv eq using pick
  have sep (i : ↥V) (_ : i ∈ Finset.univ) (j : ↥V) (_ : j ∈ Finset.univ) (ne : i ≠ j) :
      1/1000 ≤ ‖Z.compress (v i)-Z.compress (v j)‖ := by
    refine le_of_not_gt fun h => ne (Subtype.ext ?_)
    rw [← eq,← eq]
    exact kill _ (hv i) _ (hv j) (Z.compress_near hn (sub (hv i)) (sub (hv j)) small h.le)
  have c := norm_packing Finset.univ (fun i => Z.compress (v i)) (fun _ _ => Z.compress_norm _) sep
  rw [end_dim,Z.dim_space,Finset.card_univ,Fintype.card_coe] at c
  exact c

end BGT.Walks.Slice
