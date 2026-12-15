module
public import GrowthGap.WideScale

/-! Detectors with quadratic control under long conjugation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S T : Finset G} {n D i V : ℕ}

set_option exponentiation.threshold 1000000000

def Strong (M : MixedDetector S (plan n) D) : Prop :=
  ∃ Z : Slice M.O (n^400) (tiny D 65000), Z.Q = M.Z.Q

def relax {P R : Law G} {a b ε η f : ℝ} {w d : ℕ} {O : Orbit P ι w a b}
    (Z : Fine O R d ε η) (le : ε ≤ f) : Fine O R d f η :=
  have bound : ∀ s ∈ P.dom, mass (O.U s*Z.Q-Z.Q*O.U s) ≤ f ^ 2 :=
    fun s hs => (Z.total_comm s hs).trans
      (pow_le_pow_left₀ Z.ep le _)
  ⟨⟨Z.Q,Z.id,Z.st,Z.rank,Z.valid,Z.ep.trans le,
    fun s hs => op_of_mass (bound s hs),Z.energy⟩,Z.size,bound,Z.active_comm,Z.active_energy⟩

theorem relax_eq {P R : Law G} {a b ε η f : ℝ} {w d : ℕ} {O : Orbit P ι w a b}
    (Z : Fine O R d ε η) (le : ε ≤ f) : (relax Z le).Q = Z.Q := rfl

namespace Bounded
variable (v : Bounded S n D)
include v

theorem relative {P : Finset G} (sub : S ⊆ P) {a : ℕ} (le : a ≤ radius D) :
    (S^a).card ≤ 2^(n^2)*P.card :=
  (card_at v.s le).trans (v.cap.trans (Nat.mul_le_mul_left _ (card_le_card sub)))

theorem cutoff (t : Alphabet T) (sub : S ⊆ T) (inc : T ⊆ S^(long D)) :
    ∃ V, wideLow D ≤ V ∧ V ≤ wideHigh D ∧ (T^(2*V)).card ≤ D*(T^V).card := by
  have room : wideLow D*2^n ≤ wideHigh D :=
    (Nat.mul_le_mul_left _ v.h.two_pow).trans_eq (pow_succ D 110000).symm
  have cost : long D * wideHigh D ≤ radius D := by
    rw [long,wideHigh,← pow_add]; exact v.h.radius_room (by decide)
  have last : (T^(wideHigh D)).card ≤ D^n * (T^1).card := by
    rw [pow_one]
    apply (card_le_card (flatten inc)).trans
    apply (v.relative sub cost).trans
    rw [sq n,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left v.h.two_pow _)
  obtain ⟨V,lo,hi,db⟩ := ball_dilate t v.h.np (by decide : 0 < 2)
    (pow_pos v.h.dp _) room last
  rw [mul_comm V] at db
  exact ⟨_,lo,by omega,db⟩

theorem walk {P : Law G} {W : Window P ι (window D)}
    (L : Trial W (ambient v.s) T (endIndex n) (trials D) (regularizer D) (tolerance D)) :
    ∃ (i : ℕ), i < endIndex n ∧
    ∃ (B : Choice T) (O : Orbit (B.law.blend (ambient v.s) i) ι (window D)
        (D*speed i) (precision D i)), O.Controlled (2*wideBlock D i) shareRate D := by
  have h := v.h
  have p : 0 < shareRate := by norm_num [shareRate]
  have size := (card_at v.s (by decide : 2 ≤ 201)).trans
    (v.pairs.trans (Nat.mul_le_mul_right _ h.two_pow))
  obtain ⟨i,hi,A,sel⟩ := L.select p h.slow_rate
  exact ⟨i,hi,L.pair_controlled v.s p (h.prec_pos i).le h.tol_rate hi
    (h.precise i) sel (Nat.mul_pos (by decide) (h.wide_block_pos i)) (h.wide_block_twice hi.le) size
      (by linarith only [h.rlarge])⟩

theorem trial (t : Alphabet T) (inc : T ⊆ S^(long D)) (bad : ¬Holds S T D)
    (W : Window ((Choice.flat t).law.blend (ambient v.s) 0) ι (window D)) :
    Nonempty (Trial W (ambient v.s) T (endIndex n) (trials D) (regularizer D) (tolerance D)) := by
  have h := v.h
  let B := Choice.flat t
  let P := B.law.blend (ambient v.s) 0
  have a : Alphabet P.dom := blend_alpha v.s t B 0
  have sub : S ⊆ P.dom := fun _ hx =>
    mem_union_right _ (show _ ∈ S^2 from in_power v.s.unit hx (by decide))
  obtain ⟨V,lo,hi,db⟩ := v.cutoff a sub (h.wide_blend v.s inc B _)
  obtain ⟨x,hx,out⟩ := Finset.not_subset.mp bad
  have outside : x ∉ P.dom^(4*V) := by
    rw [show P.dom = T ∪ S^2 from blend_dom v.s B _]
    exact fun hx => out (pow_subset_pow_right
      (show 1 ∈ T ∪ S^2 from mem_union_left _ t.unit) (Nat.mul_le_mul_left _ hi) hx)
  have sj : 100*(hide D:ℝ) ≤ speed (endIndex n) := by
    rw [← h.max_real]
    exact_mod_cast h.far_speed
  have lc : V ≤ high D := hi.trans (Nat.pow_le_pow_right h.dp (by decide))
  obtain ⟨L⟩ := W.trial a t (Subset.refl _) (blend_dom v.s B _) (ambient_symm _) (by
    exact subset_pow a.unit (pow_pos h.dp _).ne')
    ((pow_pos h.dp _).trans_le lo) (h.cutoff_room lc) db h.reg_one h.tol_pos h.tol_one
    h.enough_steps (h.wide_initial lo) sj (h.trial_room h.far_speed) hx outside
  exact ⟨L⟩


theorem projection (hi : i ≤ endIndex n)
    (sub : T ⊆ S^(long D)) (B : Choice T)
    (O : Orbit (B.law.blend (ambient v.s) i) ι (window D)
      (D*speed i) (precision D i)) (bal : O.Controlled (2*wideBlock D i) shareRate D) :
    ∃ Z : Fine O B.law (n^400) (tiny D 65000) (activeError D i), Z.Q.rank ≤ rank n := by
  have h := v.h
  let P := B.law.blend (ambient v.s) i
  have a : 145 ≤ 96*D*speed i^2 := by
    have q := mul_le_mul_of_nonneg_left (one_le_pow₀ (speed_ge i) (n := 2)) h.rdp.le
    linarith only [q,h.rlarge]
  have rd : 2*rank n ≤ n^400 := (Nat.mul_le_mul h.nt Scale.rn).trans
    (by rw [← sq]; exact Nat.pow_le_pow_right h.np (by decide))
  have rb := (Nat.pow_le_pow_left (Scale.rn.trans h.nd) 3).trans
    (Nat.pow_le_pow_right h.dp (by decide : 3 ≤ 500))
  have vol : (P.dom^(window D)).card ≤ 2^(n^2)*P.dom.card :=
    (card_le_card (flatten_le v.s.unit (h.wide_blend v.s sub B i) h.wide_walk_room)).trans
      (v.relative (fun _ hx => mem_union_right _ (show _ ∈ S^2 from in_power v.s.unit hx (by decide))) le_rfl)
  apply O.linear_rank (Law.blend_dominated _ _ _) (Law.blend_symm B.sym (ambient_symm _) _)
    P.nonempty Subset.rfl h.rp rd (h.wide_block_pos i) h.bp rb (h.wide_mixed_room hi) vol h.scale_bits
      bal.share (h.wide_drift i) (h.wide_width i) (by unfold tiny; positivity)
  · intro s hs
    apply h.wide_error_ambient i
    apply (O.triangleScore_err _ _ _).trans
    rcases mem_union.mp hs with e|e
    · exact (bal.active s e).trans a
    exact bal.ambient _ e
  intro s hs
  exact h.wide_error_active i ((O.triangleScore_err _ _ _).trans (bal.active s hs))

theorem detector (t : Alphabet T) (inc : T ⊆ S^(long D)) (bad : ¬Holds S T D) :
    ∃ M : MixedDetector S (plan n) D, M.B = T ∧ M.Z.Q.rank ≤ rank n ∧ Strong M := by
  let P := (Choice.flat t).law.blend (ambient v.s) 0
  have a : Alphabet P.dom := blend_alpha v.s t (Choice.flat t) 0
  obtain ⟨ι,f,d,⟨W⟩⟩ := some_window (P := P) a v.h.window_pos
  obtain ⟨L⟩ := v.trial t inc bad W
  obtain ⟨i,hi,B,O,b⟩ := v.walk L
  obtain ⟨Z,rk⟩ := v.projection hi.le inc B O b
  have le : tiny D 65000 ≤ ambientError D := v.h.sized.tiny_mono (by decide : 8000 ≤ 65000)
  have r : (relax Z le).Q.rank ≤ rank n := by rw [relax_eq]; exact rk
  refine ⟨⟨v.h.sized,v.s,T,t,B,i,hi,ι,O,b.lazy,?_,relax Z le⟩,rfl,r,
    ⟨Z.toSlice,(relax_eq Z le).symm⟩⟩
  intro s hs
  have act := b.active s (by rwa [B.dom])
  exact le_of_sq_le_sq ((O.triangleScore_q _ _ _).trans (act.trans (by norm_num))) (by norm_num)

end Bounded
end BGT.Gap.Squared
