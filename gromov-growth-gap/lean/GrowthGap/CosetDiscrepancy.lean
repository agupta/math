module
public import GrowthGap.CosetPeriod

/-! Detect expansion without paying for a transversal. Given a complex
character f on N, take a power of the automorphism acting trivially on
the cosets of N in H. Apply f to the difference between that power and
the identity. The resulting function on H has only finitely many
different left translates modulo constants. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Classical Finset Characters
variable {G : Type} [Group G] {H N : Subgroup G} {g : G} {M : ℕ}

structure AffineGain (H : Subgroup G) (g : G) where
  z : ℂ
  gain : 3 < ‖z‖
  f : G → ℂ
  active : ∃ x ∈ H, f x ≠ f 1
  scale : ∀ x ∈ H, f (MulAut.conj g x) = z * f x
  R : Finset G
  one : 1 ∈ R
  inc : ∀ x ∈ R, x ∈ H
  reps : ∀ a ∈ H, ∃ t ∈ R, ∀ x ∈ H, f (a*x)-f a = f (t*x)-f t

namespace Characters.Expanding
variable {K : Type} [Group K] {σ : MulAut K}

theorem iterate (w : Expanding σ M) (p : ℕ) (x : K) :
    w.f ((σ^p) x) = w.z^p * w.f x := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ',MulAut.mul_apply,w.scale,ih,pow_succ',mul_assoc]

theorem accelerate {n : g ∈ (Subgroup.normalizer N)} (w : Expanding (turn n) M) :
    Nonempty (Expanding (turn ((Subgroup.normalizer (N : Set G)).pow_mem n M)) 1) := by
  refine ⟨w.z^M,by rw [pow_one,norm_pow]; exact w.big,w.f,w.add,w.nonzero,?_⟩
  intro x
  have eq : turn ((Subgroup.normalizer (N : Set G)).pow_mem n M) x = (turn n ^ M) x :=
    Subtype.ext (turn_pow n M x).symm
  rw [eq,w.iterate]

theorem discrepancy (c : Covers N H) (sub : N ≤ H) (norm : g ∈ (Subgroup.normalizer H))
    {n : g ∈ (Subgroup.normalizer N)} (w : Expanding (turn n) 1) : Nonempty (AffineGain H g) := by
  obtain ⟨R,one,inc,reps⟩ := c.inside sub
  obtain ⟨p,hp,per⟩ := c.period sub norm n
  let a := MulAut.conj g
  let d := fun x => (a^p) x * x⁻¹
  let F := fun x => if h : d x ∈ N then w.f ⟨d x,h⟩ else 0
  have atH (x : G) (hx : x ∈ H) : F x = w.f ⟨d x,per x hx⟩ :=
    dite_eq_left (per x hx)
  have shift (u : N) (x : G) (hx : x ∈ H) :
      F (u.val*x) = w.z^p*w.f u + F x - w.f u := by
    have eq : (⟨d (u.val*x),per _ (H.mul_mem (sub u.property) hx)⟩ : N) =
        (turn n^p) u * ⟨d x,per x hx⟩ * u⁻¹ := by
      apply Subtype.ext
      rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,turn_pow]
      change d _ = _ * d x * _
      simp [d,a,← map_pow,mul_assoc]
    have neg : w.f u⁻¹ = -w.f u := by
      have zero := w.add 1 1
      rw [one_mul] at zero
      have t := w.add u⁻¹ u
      rw [inv_mul_cancel] at t
      linear_combination -t - zero
    rw [atH _ (H.mul_mem (sub u.property) hx),eq,w.add,w.add,w.iterate,neg,atH _ hx,
      sub_eq_add_neg]
  have gain : 3 < ‖w.z‖ := by simpa using w.big
  refine ⟨w.z,gain,F,?_,?_,R,one,inc,?_⟩
  · obtain ⟨u,nz⟩ := w.nonzero
    refine ⟨u.val,sub u.property,?_⟩
    have b : w.z^p ≠ 1 := by
      have t : 1 < ‖w.z‖^p := one_lt_pow₀ (by linarith) hp.ne'
      rw [← norm_pow] at t
      exact fun he => by rw [he,norm_one] at t; exact lt_irrefl _ t
    have eq := shift u 1 H.one_mem
    rw [mul_one] at eq
    intro he
    apply mul_ne_zero (sub_ne_zero.mpr b) nz
    linear_combination he - eq
  · intro x hx
    have h : a x ∈ H := conjugate_mem norm hx
    have eq : (⟨d (a x),per _ h⟩ : N) = turn n ⟨d x,per _ hx⟩ := by
      apply Subtype.ext
      change d (a x) = a (d x)
      simp only [d,map_mul,map_inv,← MulAut.mul_apply,← pow_succ,← pow_succ']
    rw [atH _ h,eq,w.scale,atH _ hx]
  intro x hx
  obtain ⟨t,ht,m⟩ := reps _ hx
  let u := (⟨x*t⁻¹,m⟩ : N)
  have eq : u.val*t = x := inv_mul_cancel_right _ _
  refine ⟨t,ht,?_⟩
  intro y hy
  have a₁ := shift u t (inc _ ht)
  have a₂ := shift u (t*y) (H.mul_mem (inc _ ht) hy)
  rw [eq] at a₁
  rw [← mul_assoc,eq] at a₂
  rw [a₁,a₂]
  abel

end Characters.Expanding
end BGT.Gap
