module
public import GrowthGap.Counting
public import GrowthGap.RelativeNormal
public import GrowthGap.RelativeWindow

/-! Spectral cells with conjugation by an entire averaging set.
Use the left quotient of two elements in a cell. On a column
shifted by z, the difference between their translations measures
the displacement by the conjugate of the left quotient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Small
open Classical Matrix Finset Spectral
open BGT.Local BGT.Local.Paths
open scoped Pointwise

variable {G : Type} [Group G] {A : Finset G} {K : Budget}
  {s t z g : G}

variable [Fintype (W A)]
variable (h : (Global.total G).Covered K A)
include h

theorem conjugated_shift {σ τ ζ π : Equiv.Perm (W A)}
    (es : Extends s σ) (et : Extends t τ) (ez : Extends z ζ) (ep : Extends g π)
    (g4 : g ∈ (Global.total G).power A 4)
    (hs : s ∈ A) (ht : t ∈ A) (hz : z ∈ A) (eq : g = z⁻¹*(s⁻¹*t)*z)
    {v : W A → ℝ} (sv : Supported 56 v) :
    shift τ *ᵥ shift ζ *ᵥ v = shift σ *ᵥ shift ζ *ᵥ shift π *ᵥ v := by
  rw [shift_compose,shift_compose ζ,shift_compose]
  apply shift_agree
  intro i hi
  have p := sv i hi
  have p60 := pad h p (n := 60) (by decide) (by decide)
  have a := ez i p60
  have b := et (ζ i) (pad h (joined h (Local.letter hz h) p (by decide) a) (by decide) (by decide))
  have c := ep i p60
  have d := ez (π i) (joined h g4 p (by decide) c)
  have e : (ζ (π i)).val ∈ (Global.total G).power A 60 := by
    change g*i.val = (π i).val at c
    change z*(π i).val = (ζ (π i)).val at d
    have l : (ζ (π i)).val = s⁻¹*(t*(z*i.val)) := by rw [← d,← c,eq]; group
    rw [l]
    exact pad h (joined h (Local.letter (h.1.2 s hs) h)
      (joined h (Local.letter ht h) (joined h (Local.letter hz h) p (by decide)
        (show (Global.total G).mul z i.val (z*i.val) from rfl)) (by decide) rfl)
      (by decide) rfl) (by decide) (by decide)
  have f := es (ζ (π i)) e
  change z*i.val = (ζ i).val at a
  change t*(ζ i).val = (τ (ζ i)).val at b
  change g*i.val = (π i).val at c
  change z*(π i).val = (ζ (π i)).val at d
  change s*(ζ (π i)).val = (σ (ζ (π i))).val at f
  apply Subtype.ext
  change (τ (ζ i)).val = (σ (ζ (π i))).val
  rw [← b,← a,← f,← d,← c,eq]
  group

omit h in
theorem shift_diff {ι : Type} [Fintype ι] [DecidableEq ι] {σ τ ζ π : Equiv.Perm ι}
    {v : ι → ℝ} (eq : shift τ *ᵥ shift ζ *ᵥ v = shift σ *ᵥ shift ζ *ᵥ shift π *ᵥ v) :
    normSq (shift σ *ᵥ shift ζ *ᵥ v - shift τ *ᵥ shift ζ *ᵥ v) = normSq (delta π v) := by
  rw [eq,← mulVec_sub,← mulVec_sub,shift_norm,shift_norm,← delta_apply,sub_mulVec,one_mulVec]

theorem conjugated_probe {σ τ ζ π : Equiv.Perm (W A)}
    (es : Extends s σ) (et : Extends t τ) (ez : Extends z ζ) (ep : Extends g π)
    (g4 : g ∈ (Global.total G).power A 4)
    (hs : s ∈ A) (ht : t ∈ A) (hz : z ∈ A) (eq : g = z⁻¹*(s⁻¹*t)*z)
    {c : ℝ} (close : ∀ y, Supported 25 y →
      normSq (shift σ *ᵥ (Global.total G).kernel A ^ 32 *ᵥ y -
              shift τ *ᵥ (Global.total G).kernel A ^ 32 *ᵥ y) ≤ c^2 * normSq y) :
    PowerProbe π c := by
  intro x sx
  let y := shift ζ *ᵥ x
  have sy : Supported 25 y := by
    intro i nz
    have q := sx _ (show x (ζ.symm i) ≠ 0 by simpa [y,shift_apply] using nz)
    have a := ez _ (pad h q (by decide) (by decide))
    rw [Equiv.apply_symm_apply] at a
    exact joined h (Local.letter hz h) q (by decide) a
  let v := (Global.total G).kernel A ^ 32 *ᵥ x
  have sv : Supported 56 v := power_supported h (m := 32) (by decide) sx
  have eqv := conjugated_shift h es et ez ep g4 hs ht hz eq sv
  have e : (Global.total G).kernel A ^ 32 *ᵥ y = shift ζ *ᵥ v :=
    (power_commute h ez (by decide : 24+32 ≤ 60) sx).symm
  have b := close y sy
  have len : normSq y = normSq x := shift_norm _ _
  rw [e,shift_diff eqv,len] at b
  exact b


theorem conjugated_cell (hK : 1 ≤ K.base) {D : ℕ} (hd : 0 < D) :
    ∃ F ⊆ A, A.card ≤ cellCount (stageMass K) (branch K) D * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, ∀ z ∈ A, ∀ g, g = z⁻¹*(s⁻¹*t)*z →
        g ∈ (Global.total G).power A 4 →
        ∀ π : Equiv.Perm (W A), Extends g π →
          PowerProbe π (5*(precision (branch K) D:ℝ)⁻¹) := by
  have ex (s : G) (hs : s ∈ A) := extend_shift h
    (pad h (Local.letter hs h) (n := 12) (by decide) (by decide))
  choose! σ ext using ex
  let J := stages (Global.total G) A 16
  obtain ⟨N,r,a⟩ := stages_rank h hK hd (le_refl 16)
  obtain ⟨F,sub,size,close⟩ := spectral_cell (stageMass_pos K) (branch_pos K) hd N r A ⟨_,h.1.1⟩
    (fun s => shift (σ s) * J) (fun s => (shift_mass _ _).le.trans (stages_mass h hK 15))
  refine ⟨F,sub,size,?_⟩
  intro s hs t ht z hz v eq g4 π ep
  apply conjugated_probe h (ext s (sub hs)) (ext t (sub ht)) (ext z hz) ep g4 (sub hs) (sub ht) hz eq
  intro y sy
  have q : Supported 26 y := fun i nz => pad h (sy i nz) (by decide) (by decide)
  rw [show 32 = 2*16 from rfl,← stages_exact h (le_refl 16) q]
  exact close_shifts (by positivity) a _ _ y (stages_commute h (sub hs) (ext s (sub hs)) y sy)
    (stages_commute h (sub ht) (ext t (sub ht)) y sy) (close s hs t ht)

theorem monitored_cell (hK : 1 ≤ K.base) :
    ∃ F ⊆ A, A.card ≤ 2^((param K)^240) * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, ∀ z ∈ A, ∀ g, g = z⁻¹*(s⁻¹*t)*z →
        g ∈ (Global.total G).power A 4 →
          Monitored (Global.total G) A K g (extra K * time K) := by
  obtain ⟨F,sub,size,close⟩ := conjugated_cell h hK (resolution_spec K (densityScale K (1/1000))).1
  refine ⟨F,sub,size.trans (Nat.mul_le_mul_right _ ?_),?_⟩
  · have bp := branch_pos K
    have kp := param_pos K
    have k2 := param_two K
    apply (Nat.le_mul_of_pos_left _ (by positivity : 0 < param K^5*branch K^18)).trans
    apply (log_cells k2 bp (branch_le K) (resolution_le K)).trans
    apply Nat.pow_le_pow_right (by decide)
    unfold Local.Paths.bits
    have l := (show 768*2^99 ≤ 2^111 by decide).trans (Nat.pow_le_pow_left k2 111)
    apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ l) (Nat.pow_le_pow_left (branch_le K) 89)).trans
    rw [← pow_add,← pow_add]
  intro s hs t ht z hz v eq g4
  obtain ⟨π,ep⟩ := extend_shift h (pad h g4 (by decide) (by decide))
  exact probe_run h hK g4 ep (by positivity) (close _ hs _ ht _ hz _ eq g4 π ep)
    (resolution_cost K (densityScale K (1/1000)))

end BGT.Gap.Small

namespace BGT.Gap
open Classical Finset
open BGT.Local BGT.Local.Paths Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S A F : Finset G}
variable {k i t : ℕ}

theorem cell_ratios (a : Alphabet A) (sub : F ⊆ A) (ne : F.Nonempty) :
    Alphabet (F⁻¹ * F) ∧ F.card ≤ (F⁻¹ * F).card ∧ F⁻¹ * F ⊆ A^2 := by
  obtain ⟨s,hs⟩ := ne
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact mem_mul.mpr ⟨s⁻¹,inv_mem_inv hs,s,hs,inv_mul_cancel _⟩
  · intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp hu
    rw [_root_.mul_inv_rev,inv_inv]
    exact mul_mem_mul (inv_mem_inv hv) hy
  · calc
      _ = (F.image (fun x => s⁻¹*x)).card := (card_image_of_injective _ (mul_right_injective _)).symm
      _ ≤ _ := card_le_card (by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact mul_mem_mul (inv_mem_inv hs) hy)
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_inv.mp hu
  have e := a.inv _ (sub hy)
  rw [sq]
  exact mul_mem_mul e (sub hv)

/-- A dense set of short generators whose conjugates up to the
averaging radius generate a group with finite lower central term. -/
theorem wide_cell (s : Alphabet S) (k2 : 2 ≤ k)
    (vol : (S^(200*t)).card ≤ k*(S^t).card) :
    ∃ Y ⊆ S^(2*t), Alphabet Y ∧ (S^t).card ≤ 2^(k^240)*Y.card ∧
      ∀ i ≤ t, FiniteDown (gen (spin S Y i)) := by
  let K : Budget := ⟨k,1⟩
  have eq : param K = k := by simp [K,param,Nat.ceil_natCast,max_eq_right k2]
  have kp : 1 ≤ K.base := by
    change 1 ≤ (k:ℝ)
    exact_mod_cast (show 1 ≤ k by omega)
  let A := S^t
  have a : Alphabet A := s.power _
  have h := Small.profile (K := K) a (by unfold A; rwa [eq,← pow_mul,mul_comm t])
  let : Fintype (Small.W A) := (finite_window h).fintype
  obtain ⟨F,sub,bound,mon⟩ := Small.monitored_cell h kp
  rw [eq] at bound
  have pos := (card_pos.mpr ⟨_,a.unit⟩).trans_le bound
  have ne := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  obtain ⟨alpha,dens,inc⟩ := cell_ratios a sub ne
  refine ⟨F⁻¹*F,?_,alpha,bound.trans (Nat.mul_le_mul_left _ dens),?_⟩
  · rwa [mul_comm, pow_mul]
  intro j hj
  apply Small.of_monitored h kp (spin_alpha s alpha j)
  intro y hy
  obtain ⟨x,hx,w,hw,rfl⟩ := mem_spin.mp hy
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hw
  have xp : x ∈ A := s.pad hx hj
  obtain ⟨y,yy,rfl⟩ := mem_inv.mp hu
  apply mon y yy _ hv _ (a.inv _ xp) _ (by simp)
  rw [Global.power]
  exact mem_power_le a.unit
    (mem_power (in_power a.unit xp (by decide : 0 < 1)) (inc (mul_mem_mul hu hv)))
    (in_power a.unit (a.inv _ xp) (by decide : 0 < 1)) (by decide)

end BGT.Gap
