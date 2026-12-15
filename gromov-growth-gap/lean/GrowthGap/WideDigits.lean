module
public import GrowthGap.WideRun

/-! A single supply of independent digits for an entire relative
series. For every set of prefixes, retain a terminal letter from
the original alphabet. The character is chosen anew in the current
subgroup and need only see the difference of two terminal letters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T X Y : Finset G}
  {H K : Subgroup G} {D n L j k : ℕ}

def Padded (S : Finset G) (L j : ℕ) (H : Subgroup G) : Prop :=
  ∃ A ⊆ S^(3*L^2*j+1), A.card = L^j*S.card ∧
    ∀ x ∈ A, ∃ t ∈ H, ∃ s ∈ S, x = t*s

theorem Padded.start : Padded S L 0 H :=
  ⟨S,by simp,by simp,fun x hx => ⟨1,H.one_mem,x,hx,(one_mul x).symm⟩⟩

theorem Padded.mono (a : Padded S L j H) (le : H ≤ K) : Padded S L j K := by
  obtain ⟨A,inc,size,h⟩ := a
  refine ⟨A,inc,size,fun x hx => ?_⟩
  obtain ⟨t,ht,p,hp,rfl⟩ := h x hx
  exact ⟨t,le ht,p,hp,rfl⟩

theorem unique_digit (s : Alphabet S) (f : Characters K)
    (zero : ∀ x ∈ H, read f x = 0) (sub : H ≤ K)
    {y a b u v : G} (hy : y ∈ K) (pos : 0 < |read f y|)
    (bd : ∀ z ∈ sectionBall S K L, |read f z| ≤ |read f y|) (lo : 2 ≤ L)
    (ha : a ∈ H) (hb : b ∈ H) (hu : u ∈ S) (hv : v ∈ S) {i j : ℕ}
    (eq : y^(3*i)*(a*u) = y^(3*j)*(b*v)) : i = j := by
  have val (r : ℕ) (x : G) (hx : x ∈ H) :
      read f (y^(3*r)*x) = (↑(3*r:ℕ) : ℤ)*read f y := by
    rw [read_mul f (K.pow_mem hy _) (sub hx),read_pow f hy,zero _ hx,add_zero]
  have e : y^(3*i)*a = y^(3*j)*b*(v*u⁻¹) := by
    rw [← mul_assoc, mul_assoc (y^(3*j)),← eq,mul_assoc,mul_assoc,mul_inv_cancel,mul_one]
  have hi := K.mul_mem (K.pow_mem hy (3*i)) (sub ha)
  have hj := K.mul_mem (K.pow_mem hy (3*j)) (sub hb)
  have diff : v*u⁻¹ ∈ K := by
    rw [e] at hi
    exact (K.mul_mem_cancel_left hj).mp hi
  have d2 : v*u⁻¹ ∈ S^2 := by rw [sq]; exact mul_mem_mul hv (s.inv _ hu)
  have upper := bd (v*u⁻¹) (section_spec.mpr ⟨s.pad d2 lo,diff⟩)
  apply spaced pos (by simp : |(0:ℤ)| ≤ |read f y|) upper
  rw [add_zero,← val _ _ ha,e,read_mul f hj diff,val _ _ hb]

theorem Padded.step (a : Padded S L j H) (s : Alphabet S) (lo : 2 ≤ L)
    (xs : X ⊆ S^L) (sub : H ≤ gen X) (neq : ¬Enough (gen X) H) :
    ∃ y ∈ S^L, y ∈ gen X ∧ Padded S L (j+1) (extendBy H y) := by
  unfold Enough at neq
  push Not at neq
  obtain ⟨f,zero,nz⟩ := neq
  obtain ⟨y,hy,pos,bd⟩ := extreme (section_alpha s (gen X) L) (section_gen s xs le_rfl) f nz
  obtain ⟨ys,yx⟩ := section_spec.mp hy
  obtain ⟨A,inc,size,form⟩ := a
  let R := (univ : Finset (Fin L)) ×ˢ A
  let d := fun v : Fin L × G => y^(3*v.1.val)*v.2
  have inj : Set.InjOn d R := by
    rintro ⟨i,x⟩ h₁ ⟨k,z⟩ h₂ e
    obtain ⟨a,ha,u,hu,rfl⟩ := form x (mem_product.mp h₁).2
    obtain ⟨b,hb,v,hv,rfl⟩ := form z (mem_product.mp h₂).2
    have eq : i = k := Fin.ext (unique_digit s f zero sub yx pos bd lo ha hb hu hv e)
    subst k
    exact Prod.ext rfl (mul_left_cancel e)
  refine ⟨y,ys,yx,R.image d,?_,?_,?_⟩
  · intro z hz
    obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp hz
    have r : L*(3*i.val) ≤ 3*L^2 :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 i.isLt.le)).trans_eq (by ring)
    rw [Nat.mul_succ,add_right_comm,add_comm]
    exact mem_power (s.pad (repeated ys _) r) (inc (mem_product.mp hx).2)
  · rw [card_image_of_injOn inj,card_product,card_univ,Fintype.card_fin,size,pow_succ',mul_assoc]
  intro z hz
  obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨t,ht,u,hu,rfl⟩ := form x (mem_product.mp hx).2
  let E := extendBy H y
  exact ⟨_,E.mul_mem (E.pow_mem (extension_mem H y) (3*i.val))
    (base_le H y ht),u,hu,(mul_assoc _ _ _).symm⟩


set_option exponentiation.threshold 3000000000

theorem Scale.padded_cost (h : Scale n D) :
    3*radius D^2*(n+1)+1 ≤ wideRadius D := by
  have room : 3*(n+1)+1 ≤ radius D := by
    have := h.dlarge
    have := h.nd
    exact (by nlinarith : 3*(n+1)+1 ≤ D^2).trans (h.radius_room (by decide))
  have p := h.dp
  have a : 1 ≤ radius D^2 := pow_pos (p.trans_le (h.pow (by decide : 0 < 1000000000))) _
  calc
    _ ≤ radius D^2*(3*(n+1)+1) := by linarith only [a]
    _ ≤ radius D^2*radius D := Nat.mul_le_mul_left _ room
    _ = _ := by rw [← pow_succ,radius,← pow_mul]; rfl

namespace Wide
variable (v : Wide S n D)
include v

theorem limit (a : Padded S (radius D) (j+1) H) (le : j ≤ n) : j+1 ≤ n := by
  obtain ⟨A,inc,size,_⟩ := a
  have cost := (Nat.add_le_add_right
    (Nat.mul_le_mul_left (3*radius D^2) (Nat.succ_le_succ le)) 1).trans v.h.padded_cost
  have b := (card_le_card (inc.trans (pow_subset_pow_right v.s.unit cost))).trans_lt v.cap
  rw [size] at b
  have e := Nat.lt_of_mul_lt_mul_right b
  have t : 2^n ≤ radius D := v.h.two_pow.trans (v.h.pow (by decide))
  have u : 2^(n^2) ≤ radius D^n := by rw [sq n,pow_mul]; exact Nat.pow_le_pow_left t _
  exact ((Nat.pow_lt_pow_iff_right (v.h.dt.trans (v.h.pow (by decide : 0 < 1000000000)))).mp
    (e.trans_le u)).le

/-- Select only enough new generators to detect the remaining
characters. Their number is debited from the shared count. -/
theorem select (a : Padded S (radius D) j (gen Y)) (le : j ≤ n)
    (xs : X ⊆ S^(radius D)) (sub : gen Y ≤ gen X) :
    ∃ F ⊆ S^(radius D), gen F ≤ gen X ∧
      ∃ k ≤ n, j+F.card ≤ k ∧ Padded S (radius D) k (gen X) ∧ Enough (gen X) (gen (F ∪ Y)) := by
  suffices ∀ m : ℕ, n ≤ j+m → ∃ F ⊆ S^(radius D), gen F ≤ gen X ∧
      ∃ k ≤ n, j+F.card ≤ k ∧ Padded S (radius D) k (gen X) ∧ Enough (gen X) (gen (F ∪ Y))
    from this n (Nat.le_add_left _ _)
  intro m
  induction m generalizing Y j with
  | zero =>
    intro bound
    have e : Enough (gen X) (gen Y) := by
      by_contra fail
      obtain ⟨y,_,_,b⟩ := a.step v.s (v.h.dt.trans (v.h.pow (by decide))) xs sub fail
      have := v.limit b le
      omega
    exact ⟨∅,empty_subset _,gen_le.mpr (by simp),j,le,by simp,a.mono sub,by simpa⟩
  | succ m ih =>
    intro bound
    by_cases e : Enough (gen X) (gen Y)
    · exact ⟨∅,empty_subset _,gen_le.mpr (by simp),j,le,by simp,a.mono sub,by simpa⟩
    obtain ⟨y,ys,yx,b⟩ := a.step v.s (v.h.dt.trans (v.h.pow (by decide))) xs sub e
    have next := v.limit b le
    rw [← gen_insert] at b
    have inc : gen (insert y Y) ≤ gen X := by rw [gen_insert]; exact extend_le sub yx
    obtain ⟨F,fs,fx,k,kn,l,c,eq⟩ := ih b next inc (by omega)
    have cover : gen (insert y F) ≤ gen X := by rw [gen_insert]; exact extend_le fx yx
    refine ⟨insert y F,insert_subset ys fs,cover,k,kn,?_,c,?_⟩
    · have := card_insert_le y F; omega
    rw [insert_union,← union_insert]
    exact eq

end Wide
end BGT.Gap.Squared
