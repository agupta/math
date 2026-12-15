module
public import GrowthGap.CosetLength

/-! A binary word code. Insert a letter on the right, then conjugate
the whole word once. The spacing in the expanding length makes space
for the next digit. -/

@[expose] public noncomputable section
namespace BGT.Gap.AffineGain
open Classical Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {H : Subgroup G} {g x a b u v : G}
  {S A : Finset G} {c : ℝ} {M L : ℕ}

variable (w : AffineGain H g)

def Spaced (A : Finset G) (c : ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 3*c ≤ w.length (a⁻¹*b)

theorem spaced_digit (hx : x ∈ H) (ha : a ∈ H) (hb : b ∈ H)
    (sp : a ≠ b → 3*w.length x ≤ w.length (a⁻¹*b)) (hu : u ∈ ({1,x} : Finset G))
    (hv : v ∈ ({1,x} : Finset G)) (ne : (a,u) ≠ (b,v)) :
    w.length x ≤ w.length ((a*u)⁻¹*(b*v)) := by
  simp only [mem_insert,mem_singleton] at hu hv
  by_cases eq : a = b
  · subst b
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact (ne rfl).elim
    · simp
    · simpa using w.reverse (H.inv_mem hx)
    exact (ne rfl).elim
  have data {t : G} (h : t = 1 ∨ t = x) : t ∈ H ∧ w.length t ≤ w.length x := by
    rcases h with rfl|rfl
    · exact ⟨H.one_mem,w.unit.le.trans (w.nonneg _)⟩
    exact ⟨hx,le_rfl⟩
  obtain ⟨mu,cu⟩ := data hu
  obtain ⟨mv,cv⟩ := data hv
  let d := (a*u)⁻¹*(b*v)
  have md : d ∈ H := H.mul_mem (H.inv_mem (H.mul_mem ha mu)) (H.mul_mem hb mv)
  have e : a⁻¹*b = u*d*v⁻¹ := by unfold d; group
  have bound := w.triangle (H.mul_mem mu md) (H.inv_mem mv)
  rw [← e] at bound
  change _ ≤ w.length d
  linarith only [sp eq,bound,w.triangle mu md,cu,cv,w.reverse mv]

theorem doubled (norm : g ∈ (Subgroup.normalizer H)) (hx : x ∈ H) (pos : 0 < w.length x)
    (inc : ∀ a ∈ A, a ∈ H) (space : w.Spaced A (w.length x)) (s : Alphabet S)
    (xs : x ∈ S^L) (gs : g ∈ S^M) {k : ℕ} (limit : A ⊆ S^k) :
    ∃ B ⊆ S^(k+(2*M+L)), B.card = A.card*2 ∧
      (∀ a ∈ B, a ∈ H) ∧ w.Spaced B (w.length x) := by
  let T : Finset G := {1,x}
  let U := A ×ˢ T
  let F : G × G → G := fun p => MulAut.conj g (p.1*p.2)
  have tin (u : G) (hu : u ∈ T) : u ∈ H ∧ u ∈ S^L := by
    rcases mem_insert.mp hu with rfl|e
    · exact ⟨H.one_mem,one_mem_pow s.unit⟩
    rw [mem_singleton.mp e]
    exact ⟨hx,xs⟩
  have mem (p : G × G) (hp : p ∈ U) : p.1*p.2 ∈ H :=
    H.mul_mem (inc _ (mem_product.mp hp).1) (tin _ (mem_product.mp hp).2).1
  have dist (p : G × G) (hp : p ∈ U) (q : G × G) (hq : q ∈ U) (ne : p ≠ q) :
      3*w.length x ≤ w.length ((F p)⁻¹*(F q)) := by
    obtain ⟨ha,hu⟩ := mem_product.mp hp
    obtain ⟨hb,hv⟩ := mem_product.mp hq
    have d := w.spaced_digit hx (inc _ ha) (inc _ hb) (space _ ha _ hb) hu hv ne
    unfold F
    rw [← map_inv,← map_mul]
    exact (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 3)).trans
      (w.grow norm (H.mul_mem (H.inv_mem (mem _ hp)) (mem _ hq)))
  have inj : Set.InjOn F U := by
    intro p hp q hq e
    by_contra ne
    have b := dist p hp q hq ne
    rw [e,inv_mul_cancel,w.unit] at b
    linarith
  refine ⟨U.image F,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨a,u⟩ := mem_product.mp hp
    rw [show k+(2*M+L) = M+(k+L)+M by omega]
    exact mem_power (mem_power gs (mem_power (limit a) (tin _ u).2)) (inv_power s.inv gs)
  · have ne : (1:G) ≠ x := by rintro rfl; rw [w.unit] at pos; exact lt_irrefl _ pos
    rw [card_image_of_injOn inj,card_product,show T.card = 2 from card_pair ne]
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact conjugate_mem norm (mem p hp)
  intro y hy z hz ne
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
  exact dist _ hp _ hq (fun e => ne (congrArg F e))

end BGT.Gap.AffineGain
