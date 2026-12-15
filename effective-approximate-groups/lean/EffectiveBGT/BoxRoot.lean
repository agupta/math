module
public import EffectiveBGT.LatticeVolume
public import EffectiveBGT.BoxRootStatement

/-! Integer boxes. A single repeated factor forces each coordinate
of an N-th root into a short interval. For a difference root use
the minimum separately on each axis. -/

@[expose] public noncomputable section
namespace BGT
open Finset Multiplicative Classical
open scoped Pointwise
namespace Grid
open _root_.BGT.Lattice

abbrev Space (n : ℕ) := Multiplicative (Fin n → ℤ)
def ball (n N : ℕ) : Finset (Space n) := (cube n N).image ofAdd
def shifts (n N : ℕ) : Finset (Space n) :=
  (univ : Finset (Fin n → Bool)).image fun b => ofAdd (fun i => if b i then N else -(N:ℤ))

variable {n N d : ℕ} {a : Space n} {D X : Finset (Space n)}

theorem mem_ball : a ∈ ball n N ↔ ∀ i, -(N:ℤ) ≤ a.toAdd i ∧ a.toAdd i ≤ N := by
  rw [← mem_cube]
  exact ⟨fun h => by obtain ⟨b,hb,rfl⟩ := mem_image.mp h; exact hb,
    fun h => mem_image.mpr ⟨_,h,rfl⟩⟩

theorem size (n N : ℕ) : (ball n N).card = (2*N+1)^n := by
  rw [ball,card_image_of_injective _ ofAdd.injective,cube_size]

theorem unit (n N) : 1 ∈ ball n N := mem_ball.mpr (by simp)

theorem inv (ha : a ∈ ball n N) : a⁻¹ ∈ ball n N := by
  apply mem_ball.mpr
  intro i
  have b := mem_ball.mp ha i
  rw [toAdd_inv,Pi.neg_apply]
  omega

theorem sub (n N) : shifts n N ⊆ ball n N := by
  intro x hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hx
  apply mem_ball.mpr
  intro i
  rw [toAdd_ofAdd]
  have e : -(N:ℤ) ≤ N := by omega
  split <;> simp [e]

theorem shifts_inv (ha : a ∈ shifts n N) : a⁻¹ ∈ shifts n N := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp ha
  rw [← ofAdd_neg]
  refine mem_image.mpr ⟨fun i => !b i,mem_univ _,?_⟩
  apply congrArg ofAdd
  funext i
  cases h : b i <;> simp [h]

theorem count (n N) : (shifts n N).card ≤ 2^n := by
  unfold shifts
  exact card_image_le.trans (by simp)

theorem bound (n N d) : (ball n N)^d ⊆ ball n (d*N) := by
  induction d with
  | zero =>
    rw [pow_zero]
    intro x hx
    rw [mem_one.mp hx]
    exact unit _ _
  | succ d ih =>
    rw [pow_succ,Nat.succ_mul]
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
    apply mem_ball.mpr
    intro i
    have v := mem_ball.mp (ih ha) i
    have w := mem_ball.mp hb i
    rw [toAdd_mul,Pi.add_apply]
    omega

theorem cover (n N) : (ball n N)^2 ⊆ shifts n N * ball n N := by
  intro x hx
  let b := fun i => decide (0 ≤ x.toAdd i)
  let c := ofAdd (fun i => if b i then (N:ℤ) else -(N:ℤ))
  refine mem_mul.mpr ⟨c,mem_image.mpr ⟨b,mem_univ _,rfl⟩,c⁻¹*x,?_,mul_inv_cancel_left _ _⟩
  apply mem_ball.mpr
  intro i
  have v := mem_ball.mp (bound _ _ _ hx) i
  simp only [c,toAdd_mul,toAdd_inv,Pi.add_apply,Pi.neg_apply,toAdd_ofAdd,b,decide_eq_true_eq]
  split <;> omega

theorem squeezed (p : 1 ≤ N) (root : D^N ⊆ (ball n N)^d) : D ⊆ ball n d := by
  intro a ha
  apply mem_ball.mpr
  intro i
  have b := mem_ball.mp (bound _ _ _ (root (pow_mem_pow ha))) i
  rw [toAdd_pow,Pi.smul_apply,nsmul_eq_mul,Nat.cast_mul,mul_comm (d:ℤ),← mul_neg] at b
  have pos : 0 < (N:ℤ) := by omega
  exact ⟨(mul_le_mul_iff_right₀ pos).mp b.1,(mul_le_mul_iff_right₀ pos).mp b.2⟩

theorem diameter (h : X⁻¹*X ⊆ ball n d) : X.card ≤ (d+1)^n := by
  rcases X.eq_empty_or_nonempty with e|ne
  · simp [e]
  choose v hv small using fun i => exists_min_image X (fun x => x.toAdd i) ne
  let diff := fun (x : ↥X) i => x.val.toAdd i - (v i).toAdd i
  have b (x : ↥X) (i) : 0 ≤ diff x i ∧ diff x i ≤ d := by
    refine ⟨sub_nonneg.mpr (small i _ x.property),?_⟩
    have t := (mem_ball.mp (h (mul_mem_mul (inv_mem_inv (hv i)) x.property)) i).2
    simpa [diff,sub_eq_neg_add] using t
  let f : ↥X → Fin n → Fin (d+1) := fun x i => ⟨(diff x i).toNat,by have := b x i; omega⟩
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply toAdd.injective
    funext i
    have a : (diff x i).toNat = (diff y i).toNat := congrArg Fin.val (congrFun e i)
    have g := b x i
    have q := b y i
    unfold diff at *
    omega
  simpa using Fintype.card_le_of_injective f inj

end Grid

theorem boxRootObstruction : BoxRootObstruction := by
  intro n N p
  open Grid in
    exact ⟨Space n,inferInstance,inferInstance,ball n N,shifts n N,unit _ _,fun _ => inv,
      sub _ _,count _ _,fun _ => shifts_inv,cover _ _,size _ _,fun d =>
      ⟨fun _ h => (card_le_card (squeezed p h)).trans_eq (size n d),
        fun _ h => diameter (squeezed p h)⟩⟩

theorem quadraticRootObstruction : QuadraticRootObstruction := by
  intro n m
  obtain ⟨G,inst,dec,A,Z,one,inv,sub,sz,sym,cov,count,b⟩ :=
    boxRootObstruction n (2^(m+3)) (Nat.one_le_pow _ _ (by decide))
  refine ⟨G,inst,dec,A,Z,one,inv,sub,sz,sym,cov,?_⟩
  intro D h
  apply (Nat.mul_le_mul_left _ ((b 4).1 D h)).trans
  rw [count,pow_mul,← mul_pow,pow_add]
  exact Nat.pow_le_pow_left (by omega) _

end BGT
