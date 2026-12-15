module
public import GrowthGap.FiniteDiameter

/-! Permutation degree of an action on a direct power of a small
nonabelian simple group, by following the coordinate projections. -/

@[expose] public noncomputable section
namespace BGT.Factors
open Finset Subgroup Diameter Classical

variable {ι T : Type} [Group T] {M : Subgroup (MulAut (ι → T))}

theorem one_place [Finite ι] [IsSimpleGroup T] (n : Full T)
    (q : (ι → T) →* T) (sur : Function.Surjective q) :
    ∃ (i : ι) (f : T → T), ∀ x : ι → T, q x = f (x i) := by
  let p (i : ι) := Pi.evalMonoidHom (fun _ : ι => T) i
  have onto (i : ι) : Function.Surjective (p i) := fun y => ⟨fun _ => y,rfl⟩
  have some : ∃ i : ι, (p i).ker = q.ker := by
    by_contra! h
    letI := Fintype.ofFinite ι
    have meet (L : Finset ι) :
        ∃ N : Subgroup (ι → T), N.Normal ∧ N.map q = ⊤ ∧ ∀ i ∈ L, N ≤ (p i).ker := by
      induction L using Finset.induction_on with
      | empty => exact ⟨⊤,inferInstance,image_top sur,by simp⟩
      | @insert i L _ ih =>
        obtain ⟨N,_,e,s⟩ := ih
        exact ⟨(p i).ker ⊓ N,inferInstance,image_inf n (other_image sur (onto _) (h _)) e,
          fun j m => (mem_insert.mp m).elim (fun k => k.symm ▸ inf_le_left)
            (fun v => inf_le_right.trans (s j v))⟩
    obtain ⟨N,_,t,e⟩ := meet univ
    have zero : N = ⊥ := eq_bot_iff.mpr fun x hx => mem_bot.mpr
      (funext fun i => MonoidHom.mem_ker.mp (e i (mem_univ i) hx))
    rw [zero,Subgroup.map_bot] at t
    exact bot_ne_top t
  obtain ⟨i,e⟩ := some
  refine ⟨i,fun y => q (fun _ => y),?_⟩
  intro x
  rw [MonoidHom.eq_iff,← e,← MonoidHom.eq_iff]
  rfl

def fixed (M : Subgroup (MulAut (ι → T))) (i : ι) : Subgroup M where
  carrier := {g | ∀ x : ι → T, g.val x i = x i}
  one_mem' := fun _ => rfl
  mul_mem' := fun {g h} a b x => (a (h.val x)).trans (b x)
  inv_mem' := by
    intro g h x
    have e := h (g.val⁻¹ x)
    rw [MulAut.apply_inv_self] at e
    exact e.symm

theorem fixed_index [Finite ι] [Finite T] [IsSimpleGroup T] (n : Full T) (i : ι) :
    (fixed M i).index ≤ Nat.card ι * Nat.card T ^ Nat.card T := by
  let H := fixed M i
  let p := Pi.evalMonoidHom (fun _ : ι => T) i
  have onto : Function.Surjective p := fun y => ⟨fun _ => y,rfl⟩
  have ex (c : ↥M ⧸ H) : ∃ z : ι × (T → T),
      ∀ x : ι → T, c.out.val⁻¹ x i = z.2 (x z.1) := by
    obtain ⟨j,f,h⟩ := one_place n (p.comp c.out.val⁻¹.toMonoidHom)
      (onto.comp c.out.val⁻¹.surjective)
    exact ⟨(j,f),h⟩
  choose z hz using ex
  have inj : Function.Injective z := by
    intro u v e
    have m : u.out⁻¹*v.out ∈ H := by
      intro x
      have l := hz u (v.out.val x)
      rw [e,← hz v,MulAut.inv_apply,MulAut.inv_apply,MulEquiv.symm_apply_apply] at l
      exact l
    exact (QuotientGroup.out_eq' u).symm.trans ((QuotientGroup.eq.mpr m).trans
      (QuotientGroup.out_eq' v))
  have bound := Nat.card_le_card_of_injective z inj
  rwa [← index_eq_card,Nat.card_prod,Nat.card_fun] at bound

theorem detected [Finite ι] [Finite T] [IsSimpleGroup T] (n : Full T)
    (M : Subgroup (MulAut (ι → T))) :
    Detected M (Nat.card ι * Nat.card T ^ Nat.card T) := by
  intro g ne
  by_contra! h
  apply ne
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  exact funext fun i => h (fixed M i) (fixed_index n i) x

end BGT.Factors
