module
public import GrowthGap.CosetCode
public import GrowthGap.GapAdapted

/-! A relative bound. The extreme digit is chosen in a section large
enough to include the differences of two terminal letters. -/

@[expose] public noncomputable section
namespace BGT.Gap.AffineGain
open Classical Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {H : Subgroup G} {g x : G}
  {S Y : Finset G} {M L : ℕ}

variable (w : AffineGain H g)

theorem code (norm : g ∈ (Subgroup.normalizer H)) (hx : x ∈ H) (pos : 0 < w.length x)
    (s : Alphabet S) (xs : x ∈ S^L) (gs : g ∈ S^M) (m : ℕ) :
    ∃ B ⊆ S^(m*(2*M+L)), B.card = 2^m ∧
      (∀ a ∈ B, a ∈ H) ∧ w.Spaced B (w.length x) := by
  induction m with
  | zero =>
    refine ⟨{1},by simp,by simp,fun _ e => (mem_singleton.mp e).symm ▸ H.one_mem,?_⟩
    intro a ha b hb ne
    exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  | succ m ih =>
    obtain ⟨A,sub,sz,inc,sp⟩ := ih
    rw [Nat.succ_mul,pow_succ,← sz]
    exact w.doubled norm hx pos inc sp s xs gs sub

include w in
theorem growth (norm : g ∈ (Subgroup.normalizer H)) (s : Alphabet S) (gs : g ∈ S^M) (lo : 2 ≤ L)
    (ys : Y ⊆ S^L) (genY : gen Y = H) (m : ℕ) :
    2^m*S.card ≤ (S^(m*(2*M+L)+1)).card := by
  have genB : gen (sectionBall S H L) = H := by
    rw [← genY]
    exact section_gen s ys le_rfl
  obtain ⟨x,hx,pos,bd⟩ := w.extreme (section_alpha s H L) genB
  obtain ⟨xs,xh⟩ := section_spec.mp hx
  obtain ⟨A,sub,sz,inc,sp⟩ := w.code norm xh pos s xs gs m
  let T := A ×ˢ S
  let F : G × G → G := fun p => p.1*p.2
  have inj : Set.InjOn F T := by
    rintro ⟨a,u⟩ ha ⟨b,v⟩ hb eq
    obtain ⟨ma,mu⟩ := mem_product.mp ha
    obtain ⟨mb,mv⟩ := mem_product.mp hb
    change a*u = b*v at eq
    have e : a = b := by
      by_contra ne
      have d : a⁻¹*b ∈ S^L := by
        have h : a⁻¹*b = u*v⁻¹ := by
          rw [← mul_inv_eq_of_eq_mul eq]
          group
        rw [h]
        exact s.pad (by rw [sq]; exact mul_mem_mul mu (s.inv _ mv)) lo
      have small := bd _ (section_spec.mpr ⟨d,H.mul_mem (H.inv_mem (inc _ ma)) (inc _ mb)⟩)
      have big := sp _ ma _ mb ne
      linarith
    subst b
    exact Prod.ext rfl (mul_left_cancel eq)
  have size : (T.image F).card = 2^m*S.card := by
    rw [card_image_of_injOn inj,card_product,sz]
  rw [← size,pow_succ]
  apply card_le_card
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨a,u⟩ := mem_product.mp hp
  exact mul_mem_mul (sub a) u

end BGT.Gap.AffineGain
