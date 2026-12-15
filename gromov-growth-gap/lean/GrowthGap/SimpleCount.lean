module
public import GrowthGap.SimpleMaps
public import GrowthGap.KernelGap

/-! A bound on the number of kernels of maps to a nonabelian simple group,
obtained by maintaining surjectivity in a tree of commutators. -/

@[expose] public noncomputable section
namespace BGT.Factors
open Finset Subgroup Forest Gap Classical
open scoped Pointwise

variable {G T : Type} [Group G] [Group T] {q : G →* T}
  {m W D h : ℕ} [DecidableEq G] {S : Finset G}

theorem separate (sur : Function.Surjective q) (perf : Full T)
    (L : Finset (Subgroup G)) (size : L.card ≤ 2^h)
    (ok : ∀ H ∈ L, Admissible H D ∧ H.map q = ⊤) :
    ∃ N, Tree G (fun K => Admissible K D) h N ∧ N.map q = ⊤ ∧ ∀ H ∈ L, N ≤ H := by
  induction h generalizing L with
  | zero =>
    rw [pow_zero] at size
    rcases L.eq_empty_or_nonempty with e|⟨K,hK⟩
    · exact ⟨⊤,.leaf (top_admissible G D) inferInstance,image_top sur,by simp [e]⟩
    exact ⟨K,.leaf (ok K hK).1 (ok K hK).1.1,(ok K hK).2,
      fun H hH => (card_le_one.mp size K hK H hH).le⟩
  | succ h ih =>
    obtain ⟨I,J,rfl,si,sj⟩ := halves L size
    obtain ⟨U,u,x,p⟩ := ih I si (fun H e => ok H (mem_union_left _ e))
    obtain ⟨V,v,y,t⟩ := ih J sj (fun H e => ok H (mem_union_right _ e))
    letI := u.normal
    letI := v.normal
    refine ⟨_,.fork u v,image_bracket perf x y,?_⟩
    intro H hH
    exact (mem_union.mp hH).elim (fun e => (commutator_le_left _ _).trans (p H e))
      (fun e => (commutator_le_right _ _).trans (t H e))

theorem list_kernels [IsSimpleGroup T] (v : Room S m W) (b : Forest.Budget m D)
    (le : root m D ≤ W) (d : NormalDiameter T D) (perf : Full T) :
    ∃ L : Finset (Subgroup G), L.card < m ∧
      ∀ q : G →* T, Function.Surjective q → q.ker ∈ L := by
  have sm : W*m ≤ (2*m+W)*m+W :=
    (Nat.mul_le_mul_right m (by omega : W ≤ 2*m+W)).trans (Nat.le_add_right _ _)
  have cap := (card_le_card (pow_subset_pow_right v.s.unit sm)).trans_lt v.cap
  obtain ⟨L,lt,good,all⟩ := choose_kernels v.s cap
    (fun K => ∃ f : G →* T, Function.Surjective f ∧ f.ker = K)
  refine ⟨L,lt,?_⟩
  intro q sur
  by_contra miss
  have ok : ∀ H ∈ L, Admissible H D ∧ H.map q = ⊤ := by
    intro H h
    obtain ⟨f,onto,rfl⟩ := good H h
    exact ⟨d.admissible onto,other_image sur onto (fun e => miss (e ▸ h))⟩
  have size : L.card ≤ 2^Forest.height m := lt.le.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  obtain ⟨N,t,e,sub⟩ := separate sur perf L size ok
  have small := (t.short v b.min b.lo le).mono v.s le
  have incl : N ≤ q.ker := by
    obtain ⟨X,_,xs,h⟩ := small.words
    exact h ▸ gen_le.mpr (fun x hx =>
      all x (xs hx) (fun H hH => sub H hH (h ▸ letter hx)) q.ker ⟨q,sur,rfl⟩)
  exact bot_ne_top (((Subgroup.map_eq_bot_iff _).mpr incl).symm.trans e)

theorem bound_kernels [IsSimpleGroup T] (v : Room S m W) (b : Forest.Budget m D)
    (le : root m D ≤ W) (d : NormalDiameter T D) (perf : Full T)
    (J : Set (Subgroup G)) (mem : ∀ K ∈ J, ∃ f : G →* T, Function.Surjective f ∧ f.ker = K) :
    Finite J ∧ Nat.card J < m := by
  obtain ⟨L,lt,ok⟩ := list_kernels v b le d perf
  have incl (K : J) : K.val ∈ L := by
    obtain ⟨f,sur,e⟩ := mem K.val K.property
    rw [← e]
    exact ok _ sur
  let i : J → ↥L := fun K => ⟨K.val,incl K⟩
  have inj : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (fun z : ↥L => z.val) e)
  refine ⟨Finite.of_injective i inj,?_⟩
  apply lt_of_le_of_lt (Nat.card_le_card_of_injective i inj)
  rwa [Nat.card_eq_fintype_card,Fintype.card_coe]

end BGT.Factors
