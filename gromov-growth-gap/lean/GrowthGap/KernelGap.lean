module
public import GrowthGap.KernelGapStatement
public import GrowthGap.ForestObstruction
public import GrowthGap.SquareBalls

/-! The balanced tree obstruction applied to arbitrary quotients. -/

@[expose] public noncomputable section
namespace BGT
open Finset Subgroup Forest Gap Classical
open scoped Pointwise

variable {F G : Type} [Group F] [Group G] {D : ℕ}

theorem normalDiameter_of_card [Finite F] (le : Nat.card F ≤ D) : NormalDiameter F D := by
  intro _ X one inv _
  have cap := (Nat.card_le_card_of_injective (fun x : ↥(X^D) => x.val)
    Subtype.val_injective).trans le
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at cap
  exact Squared.small_ball ⟨one,inv⟩ cap

theorem NormalDiameter.admissible [DecidableEq G] (d : NormalDiameter F D) {q : G →* F}
    (sur : Function.Surjective q) : Admissible q.ker D := by
  refine ⟨inferInstance,?_⟩
  intro X a norm x hx
  have n : (gen (X.image q)).Normal := by rw [gen_image]; exact norm.map q sur
  have mem : q x ∈ gen (X.image q) := by rw [gen_image]; exact mem_map_of_mem q hx
  have b := alpha_image q a
  have word := d _ b.unit b.inv n _ mem
  rw [← image_pow] at word
  obtain ⟨y,hy,e⟩ := mem_image.mp word
  exact ⟨y,hy,(gen X).mul_mem ((gen X).inv_mem (Gap.word hy)) hx,(q.eq_iff).mp e.symm⟩

theorem simultaneousKernelGap : SimultaneousKernelGap := by
  intro G _ _ S one inv top m D pos le cap bad
  have v : Sparse S m D := ⟨⟨pos,le⟩,⟨one,inv⟩,top,cap⟩
  obtain ⟨P,u,inf,perf,k,_⟩ := v.core bad
  obtain ⟨X,_,sub,e⟩ := u.words
  exact ⟨P,u.norm,u.fg,inf,perf,⟨X,sub,e⟩,fun _ _ _ sur d => k _ (d.admissible sur)⟩

variable [DecidableEq G] {S : Finset G}

theorem Forest.KernelAt.of_generators {K : Subgroup G} (s : Alphabet S)
    (n : K.Normal) (i : K.FiniteIndex) {X : Finset G} (xs : X ⊆ S^(2*D+1))
    (e : gen X = K) : KernelAt S D K := by
  subst K
  exact ⟨i,n,_,section_alpha s _ _,filter_subset _ _,section_gen s xs le_rfl⟩

theorem Forest.KernelAt.of_image [DecidableEq F] (s : Alphabet S) (top : gen S = ⊤)
    {q : G →* F} (h : ∀ g : G, q g ∈ (S.image q)^D) : KernelAt S D q.ker := by
  have rep : ShortCover (S^D) q.ker (gen S) := by
    intro g _
    have mem := h g
    rw [← image_pow] at mem
    obtain ⟨y,hy,e⟩ := mem_image.mp mem
    exact ⟨y,hy,q.eq_iff.mp e.symm⟩
  obtain ⟨X,xs,x,e⟩ := rep.schreier s (by rw [top]; exact le_top)
  rw [top] at rep
  exact ⟨Covers.finiteIndex ⟨_,rep⟩,inferInstance,X,x,xs,e⟩

theorem shortKernelGap : ShortKernelGap := by
  intro G _ _ S one inv top m D pos le cap bad
  have v : Sparse S m D := ⟨⟨pos,le⟩,⟨one,inv⟩,top,cap⟩
  obtain ⟨P,u,inf,perf,k,_⟩ := v.kernel_core bad
  obtain ⟨X,_,sub,e⟩ := u.words
  exact ⟨P,u.norm,u.fg,inf,perf,⟨X,sub,e⟩,
    fun K n i _ xs h => k K (.of_generators v.s n i xs h),
    fun _ _ _ q h => k _ (.of_image v.s v.top h)⟩

end BGT
