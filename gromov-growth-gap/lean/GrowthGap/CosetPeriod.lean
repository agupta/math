module
public import GrowthGap.TraceCharacter
public import GrowthGap.GapIndex
public import GrowthGap.GapBrackets

/-! A power acting trivially on the finite set of cosets. No index
estimate is required. We use representatives with the subgroup factor
on the left. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Classical Finset
variable {G : Type} [Group G] {H N : Subgroup G} {g : G}

theorem Covers.inside (c : Covers N H) (sub : N ≤ H) :
    ∃ R : Finset G, 1 ∈ R ∧ (∀ t ∈ R, t ∈ H) ∧ ∀ x ∈ H, ∃ t ∈ R, x*t⁻¹ ∈ N := by
  obtain ⟨S,one,rep⟩ := c.reps
  refine ⟨S.filter (· ∈ H),mem_filter.mpr ⟨one,H.one_mem⟩,
    fun _ e => (mem_filter.mp e).2,?_⟩
  intro x hx
  obtain ⟨t,ht,m⟩ := rep _ hx
  exact ⟨t,mem_filter.mpr ⟨ht,by
    simpa [mul_assoc] using H.mul_mem (H.inv_mem (sub m)) hx⟩,m⟩

theorem conj_mem (norm : g ∈ (Subgroup.normalizer H)) {x : G} (hx : x ∈ H) (j : ℕ) :
    (MulAut.conj g ^ j) x ∈ H := by
  rw [← map_pow]
  exact conjugate_mem ((Subgroup.normalizer (H : Set G)).pow_mem norm _) hx

theorem Covers.period (c : Covers N H) (sub : N ≤ H) (norm : g ∈ (Subgroup.normalizer H))
    (n : g ∈ (Subgroup.normalizer N)) :
    ∃ p : ℕ, 0 < p ∧ ∀ x ∈ H, (MulAut.conj g ^ p) x * x⁻¹ ∈ N := by
  obtain ⟨R,_,inc,rep⟩ := c.inside sub
  let a := MulAut.conj g
  have pick (i : ℕ) (u : ↥R) : ∃ v : ↥R, (a^i) u.val * v.val⁻¹ ∈ N := by
    obtain ⟨t,ht,m⟩ := rep _ (conj_mem norm (inc _ u.property) i)
    exact ⟨⟨t,ht⟩,m⟩
  choose v hv using pick
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite v
  obtain ⟨i,j,lt,eq⟩ : ∃ i j : ℕ, i < j ∧ v i = v j :=
    ne.lt_or_gt.elim (fun h => ⟨i,j,h,e⟩) (fun h => ⟨j,i,h,e.symm⟩)
  have short (t : ↥R) : (a^(j-i)) t.val * t.val⁻¹ ∈ N := by
    have d := hv i t
    rw [eq] at d
    have f : (a^j) t.val * ((a^i) t.val)⁻¹ ∈ N := by
      simpa [mul_assoc] using N.mul_mem (hv j t) (N.inv_mem d)
    apply (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (N : Set G)).pow_mem n i) _).mpr
    change MulAut.conj (g^i) _ ∈ N
    rw [map_pow,map_mul,map_inv]
    change (a^i) ((a^(j-i)) t.val) * ((a^i) t.val)⁻¹ ∈ N
    rwa [← MulAut.mul_apply,← pow_add,Nat.add_sub_of_le lt.le]
  refine ⟨j-i,by omega,?_⟩
  intro x hx
  obtain ⟨t,ht,m⟩ := rep x hx
  have f := N.mul_mem (N.mul_mem (conj_mem n m (j-i)) (short ⟨t,ht⟩)) (N.inv_mem m)
  change (a^(j-i)) (x*t⁻¹) * ((a^(j-i)) t * t⁻¹) * (x*t⁻¹)⁻¹ ∈ N at f
  simpa [map_mul,map_inv,mul_assoc,a] using f

end BGT.Gap
