module
public import GrowthGap.SimpleDescent
public import GrowthGap.SimpleCount

/-! A small orbit of simple kernels yields an action on a direct power.
Its kernel contains every ambient normal subgroup killed on the given section. -/

@[expose] public noncomputable section
namespace BGT.Factors
open Subgroup LinearLength Forest Classical

variable {G T : Type} [Group G] [Group T] {P : Subgroup G} [P.Normal]
  {m W D : ℕ}

def turn (f : P →* T) (g : G) : P →* T :=
  f.comp (conjugation P g).toMonoidHom

theorem turn_surj {f : P →* T} (sur : Function.Surjective f) (g : G) :
    Function.Surjective (turn f g) := sur.comp (conjugation P g).surjective

theorem turn_mul (f : P →* T) (g h : G) (x : P) :
    turn f (g*h) x = turn f g (conjugation P h x) := by
  change f (conjugation P (g*h) x) = _
  rw [map_mul]
  rfl

theorem turn_zero {K : Subgroup G} (n : K.Normal) (f : P →* T)
    (zero : ∀ x : P, x.val ∈ K → f x = 1) (g : G) {h : G} (hh : h ∈ K) (x : P) :
    turn f g (conjugation P h x) = turn f g x := by
  have inside : (conjugation P h x * x⁻¹ : P).val ∈ K := by
    change h*x.val*h⁻¹*x.val⁻¹ ∈ K
    rw [mul_assoc, mul_assoc, ← mul_assoc x.val]
    exact K.mul_mem hh (n.conj_mem _ (K.inv_mem hh) _)
  have e := zero (conjugation P g (conjugation P h x * x⁻¹)) (n.conj_mem _ inside _)
  rw [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at e
  exact e

theorem action [DecidableEq ↥P] [IsSimpleGroup T] {f : P →* T} (sur : Function.Surjective f)
    (perf : Full T) {S : Finset P} (v : Room S m W) (b : Forest.Budget m D)
    (le : root m D ≤ W) (d : NormalDiameter T D) :
    ∃ (ι : Type) (_ : Nonempty ι) (_ : Finite ι), Nat.card ι < m ∧
      ∃ (t : P →* (ι → T)) (a : G →* MulAut (ι → T)), Function.Surjective t ∧
        (∀ (g : G) (x : P), a g (t x) = t (conjugation P g x)) ∧
        (∀ i j : ι, ∃ g ∈ a.range, ∀ x : ι → T, g x i = x j) ∧
        ∀ K : Subgroup G, K.Normal → (∀ x : P, x.val ∈ K → f x = 1) → K ≤ a.ker := by
  let J := Set.range fun g => (turn f g).ker
  have key (g : G) : (turn f g).ker ∈ J := ⟨g,rfl⟩
  have mem : ∀ K ∈ J, ∃ q : P →* T, Function.Surjective q ∧ q.ker = K := by
    rintro K ⟨g,rfl⟩
    exact ⟨_,turn_surj sur g,rfl⟩
  obtain ⟨fin,lt⟩ := bound_kernels v b le d perf J mem
  let u (i : J) : G := i.property.choose
  let p (i : J) := turn f (u i)
  have e (i : J) : (p i).ker = i.val := i.property.choose_spec
  have distinct : Function.Injective fun i => (p i).ker :=
    fun i j h => Subtype.ext ((e i).symm.trans (h.trans (e j)))
  let t := simultaneous p
  have onto : Function.Surjective t :=
    simultaneous_surj perf (fun i => turn_surj sur (u i)) distinct
  have stable (g : G) (x : P) (hx : x ∈ t.ker) : conjugation P g x ∈ t.ker := by
    apply MonoidHom.mem_ker.mpr
    funext i
    let j : J := ⟨_,key (u i*g)⟩
    have h : x ∈ (p j).ker := MonoidHom.mem_ker.mpr (congrFun (MonoidHom.mem_ker.mp hx) j)
    rw [e] at h
    change turn f (u i) (conjugation P g x) = 1
    rw [← turn_mul]
    exact MonoidHom.mem_ker.mp h
  obtain ⟨a,lift⟩ := descend (conjugation P) t onto stable
  refine ⟨J,⟨⟨_,key 1⟩⟩,fin,lt,t,a,onto,lift,?_,?_⟩
  · intro i j
    refine ⟨a ((u i)⁻¹*u j),⟨_,rfl⟩,?_⟩
    intro x
    obtain ⟨y,rfl⟩ := onto x
    rw [lift]
    change turn f (u i) (conjugation P ((u i)⁻¹*u j) y) = turn f (u j) y
    rw [← turn_mul,mul_inv_cancel_left]
  intro K n zero h hh
  apply MonoidHom.mem_ker.mpr
  apply MulEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := onto x
  rw [lift]
  exact funext fun i => turn_zero n f zero (u i) hh y

end BGT.Factors
