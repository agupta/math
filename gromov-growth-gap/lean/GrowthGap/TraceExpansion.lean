module
public import GrowthGap.TraceSpectrum

/-! A quantitative alternative over the integers. A non-quasi-unipotent
automorphism in rank at most r has a complex eigenvalue whose modulus
exceeds three after 24 r² powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Spectrum
open Matrix Polynomial Classical Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r p : ℕ}

theorem finite_orbit {s : Finset ℂ} {z : ℂ} (nz : z ≠ 0) (mem : z ∈ s)
    (hp : 1 < p) (stable : ∀ x ∈ s, x^p ∈ s) : IsOfFinOrder z := by
  have orbit (j : ℕ) : z^(p^j) ∈ s := by
    induction j with
    | zero => simpa using mem
    | succ j ih => rw [pow_succ,pow_mul]; exact stable _ ih
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => (⟨z^(p^j),orbit j⟩ : ↥s))
  have a {l m : ℕ} (lt : l < m) (eq : z^l = z^m) : IsOfFinOrder z := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨m-l,by omega,mul_left_cancel₀ (pow_ne_zero l nz) ?_⟩
    rw [← pow_add,Nat.add_sub_of_le lt.le,mul_one,eq]
  rcases ne.lt_or_gt with lt|lt
  · exact a (Nat.pow_lt_pow_right hp lt) (congrArg Subtype.val e)
  exact a (Nat.pow_lt_pow_right hp lt) (congrArg Subtype.val e.symm)

theorem roots_of_unity (A : Matrix ι ι ℂ)
    (h : ∀ z ∈ spectrum ℂ A, IsOfFinOrder z) :
    ∃ t k : ℕ, 0 < t ∧ (A^t-1)^k = 0 := by
  let s := A.charpoly.roots
  let t := ∏ z ∈ s.toFinset, orderOf z
  have pos : 0 < t := prod_pos fun z hz =>
    (h _ ((roots_spec _ _).mp (Multiset.mem_toFinset.mp hz))).orderOf_pos
  let f := (X:ℂ[X])^t-1
  have dv (z : ℂ) (hz : z ∈ s) : X-C z ∣ f := by
    apply dvd_iff_isRoot.mpr
    obtain ⟨m,hm⟩ : orderOf z ∣ t := dvd_prod_of_mem _ (Multiset.mem_toFinset.mpr hz)
    simp [IsRoot.def,f,hm,pow_mul,pow_orderOf_eq_one]
  have all : A.charpoly ∣ f^s.card := by
    have d := Multiset.prod_dvd_prod_of_dvd (fun z => X-C z) (fun _ => f) dv
    rw [Multiset.map_const',Multiset.prod_replicate] at d
    rwa [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic]
  obtain ⟨q,hq⟩ := all
  refine ⟨t,s.card,pos,?_⟩
  have a : aeval A (f^s.card) = 0 := by
    rw [hq,map_mul,aeval_self_charpoly,zero_mul]
  simpa only [f,map_pow,map_sub,aeval_X,map_one] using a

theorem unipotent (A : Matrix ι ι ℤ) (unit : IsUnit A) (hr : 0 < r)
    (rank : Fintype.card ι ≤ r)
    (small : ∀ z ∈ spectrum ℂ (embed A), ‖z‖^(24*r^2) ≤ 3) :
    ∃ t k : ℕ, 0 < t ∧ (A^t-1)^k = 0 := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (6*r) (by omega)
  let B := embed A
  let s := B.charpoly.roots.toFinset
  have mem (z : ℂ) : z ∈ s ↔ z ∈ spectrum ℂ B :=
    Multiset.mem_toFinset.trans (roots_spec _ _)
  have periodic (z : ℂ) (hz : z ∈ spectrum ℂ B) : IsOfFinOrder z := by
    have nz : z ≠ 0 := by
      rintro rfl
      exact (spectrum.zero_mem_iff _).mp hz (unit.map embed)
    have ne : (spectrum ℂ B).Nonempty := ⟨z,hz⟩
    apply finite_orbit nz ((mem _).mpr hz) hp.one_lt
    intro x hx
    apply (mem _).mpr
    apply spectrum_subset (A := B) (B := B^p) rank ne
      (fun _ hj => short_trace A rank hp lo (by omega) ne small hj)
    exact spectrum.pow_mem_pow _ _ ((mem _).mp hx)
  obtain ⟨t,k,ht,eq⟩ := roots_of_unity B periodic
  exact ⟨t,k,ht,embed_injective (by rw [map_pow,map_sub,map_pow,map_one,map_zero]; exact eq)⟩

end BGT.Gap.Spectrum
