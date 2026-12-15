module
public import GrowthGap.PerfectGapStatement
public import GrowthGap.LayerReal

/-! Reduction to an infinite short perfect derived subgroup and the
stretched exponential gap for groups excluding this obstruction. -/

@[expose] public section
namespace BGT
open Layers Finset
open scoped Pointwise

theorem shortPerfectReduction : ShortPerfectReduction := by
  intro G _ _ S one inv top m hm cap
  have s : Slow S m := ⟨⟨one,inv⟩,top,hm,cap⟩
  obtain ⟨T,_,sub,e⟩ := s.short (le_refl _)
  refine ⟨s.stop,s.perfect,s.fg,⟨T,sub,e⟩,s.quotient,?_⟩
  intro fin
  obtain ⟨_,N,_,fi,v⟩ := s.finite_end fin
  exact ⟨N,fi.finiteIndex,v⟩

theorem stretchedPerfectObstruction : StretchedPerfectObstruction := by
  intro G _ _ S one inv top R big vol bad
  rcases Layers.extract ⟨one,inv⟩ top big vol with fin|⟨m,s,rad⟩
  · exact (bad ⟨⊥,inferInstance,inferInstance⟩).elim
  have lr : length m ≤ R :=
    (Nat.pow_le_pow_right (by have := s.pos; omega : 0 < 2*m) (by decide : 241 ≤ 256)).trans rad
  have lm := (length_ge s.pos).trans lr
  obtain ⟨T,_,sub,e⟩ := s.short (le_refl _)
  refine ⟨limit m,Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right lm) _),
    ?_,s.fg,s.perfect,⟨T,sub.trans (pow_subset_pow_right one lr),e⟩,s.quotient⟩
  exact ⟨fun fin => bad ((shortPerfectReduction G S one inv top m s.pos s.cap).2.2.2.2.2 fin)⟩

theorem stretchedPerfectGap : StretchedPerfectGap := by
  intro G _ _ S one inv top cond R big vol
  by_contra bad
  obtain ⟨d,_,inf,fg,perf,_⟩ := stretchedPerfectObstruction G S one inv top R big vol bad
  exact inf.not_finite (cond _ inferInstance fg perf)

theorem stretchedResidualGap : StretchedResidualGap := by
  intro G _ _ S one inv top sep
  apply stretchedPerfectGap G S one inv top
  intro D _ _ perf
  have deep (n : ℕ) : D ≤ Subgroup.derivedSeries G n := by
    induction n with
    | zero => exact le_top
    | succ i ih => exact perf.ge.trans (Subgroup.commutator_mono ih ih)
  have eq : D = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    by_contra ne
    obtain ⟨F,_,sol,q,out⟩ := sep x ne
    exact not_solvable_of_mem_derivedSeries out (fun i =>
      Subgroup.map_derivedSeries_le_derivedSeries q i (Subgroup.mem_map_of_mem q (deep i hx))) sol
  rw [eq]
  infer_instance

end BGT
