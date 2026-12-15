module
public import GrowthGap.PrimeTrace

/-! A polynomial separating one spectral point from two finite spectra.
Equality of the first 2d traces transfers the spectrum without requiring
a basis of eigenvectors or an assumption of diagonalizability. -/

@[expose] public noncomputable section
namespace BGT.Gap.Spectrum
open Matrix Polynomial Classical Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem one_nonzero_sum {b : ℂ} (nz : b ≠ 0) (s : Multiset ℂ)
    (bd : ∀ x ∈ s, x = 0 ∨ x = b) (mem : b ∈ s) : s.sum ≠ 0 := by
  have eq (m : Multiset ℂ) (h : ∀ x ∈ m, x = 0 ∨ x = b) :
      m.sum = (m.count b : ℂ)*b := by
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a m ih =>
      rw [Multiset.sum_cons,ih (fun _ hx => h _ (Multiset.mem_cons_of_mem hx))]
      rcases h _ (Multiset.mem_cons_self _ _) with rfl|rfl
      · simp [nz]
      simp [add_mul,add_comm]
  rw [eq s bd]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Multiset.count_ne_zero.mpr mem)) nz

theorem same_trace {A B : Matrix ι ι ℂ}
    (h : ∀ j < r, (A^j).trace = (B^j).trace)
    (f : ℂ[X]) (deg : f.natDegree < r) :
    (aeval A f).trace = (aeval B f).trace := by
  rw [aeval_eq_sum_range,aeval_eq_sum_range,trace_sum,trace_sum]
  apply sum_congr rfl
  intro i hi
  rw [trace_smul,trace_smul,h i ((mem_range.mp hi).trans_le deg)]

theorem spectrum_subset {A B : Matrix ι ι ℂ}
    (rank : Fintype.card ι ≤ r) (ne : (spectrum ℂ A).Nonempty)
    (h : ∀ j < 2*r, (A^j).trace = (B^j).trace) :
    spectrum ℂ B ⊆ spectrum ℂ A := by
  intro z hz
  by_contra no
  let s := A.charpoly.roots.toFinset ∪ B.charpoly.roots.toFinset
  have smem (x : ℂ) : x ∈ s ↔ x ∈ spectrum ℂ A ∨ x ∈ spectrum ℂ B := by
    simp only [s,mem_union,Multiset.mem_toFinset,roots_spec]
  have size : s.card ≤ 2*r := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (A.charpoly.roots.toFinset_card_le.trans ((count_roots _).trans rank))
      (B.charpoly.roots.toFinset_card_le.trans ((count_roots _).trans rank)))
  let f := ∏ x ∈ s.erase z, (X - C x)
  have deg : f.natDegree < 2*r := by
    unfold f
    rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)]
    simpa using (card_erase_lt_of_mem ((smem _).mpr (.inr hz))).trans_le size
  have kill (x : ℂ) (m : x ∈ s) (nx : x ≠ z) : f.eval x = 0 := by
    unfold f
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨nx,m⟩) (by simp)
  have nz : f.eval z ≠ 0 := by
    unfold f
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun x hx => by
      simpa only [eval_sub,eval_X,eval_C,sub_ne_zero] using (mem_erase.mp hx).1.symm
  have t : (aeval A f).trace = 0 := by
    rw [trace_eq_sum_roots_charpoly]
    apply Multiset.sum_eq_zero
    intro x hx
    rw [roots_spec,spectrum.map_polynomial_aeval_of_nonempty _ _ ne] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact kill y ((smem _).mpr (.inl hy)) (by rintro rfl; exact no hy)
  rw [same_trace h _ deg,trace_eq_sum_roots_charpoly] at t
  apply one_nonzero_sum nz _ _ _ t
  · intro x hx
    rw [roots_spec,spectrum.map_polynomial_aeval_of_nonempty _ _ ⟨z,hz⟩] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    by_cases eq : y = z
    · exact .inr (congrArg (fun u => f.eval u) eq)
    exact .inl (kill y ((smem _).mpr (.inr hy)) eq)
  rw [roots_spec,spectrum.map_polynomial_aeval_of_nonempty _ _ ⟨z,hz⟩]
  exact ⟨z,hz,rfl⟩

end BGT.Gap.Spectrum
