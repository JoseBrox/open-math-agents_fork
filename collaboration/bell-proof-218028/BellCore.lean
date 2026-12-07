/- AI-assisted formalization, author account: JoseBrox.
   Checked components only: this file does not prove SharpnessClaim. -/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- AI-assisted formalization, author account: JoseBrox.
   Statement for review: sharp-quantum-bell-setting-bound. -/

set_option autoImplicit false
open Matrix
open scoped BigOperators ComplexOrder
noncomputable section
namespace SharpBellSettingBound

def settings (X A : ℕ) : ℕ := A ^ X - X * (A - 1)

abbrev Behavior (X A K B : ℕ) := Fin X → Fin K → Fin A → Fin B → ℝ

def tensor {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (N : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  fun i j => M i.1 j.1 * N i.2 j.2

def Quantum {X A K B : ℕ} (p : Behavior X A K B) : Prop :=
  ∃ (m n : ℕ) (_hm : 0 < m) (_hn : 0 < n)
    (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (M : Fin X → Fin A → Matrix (Fin m) (Fin m) ℂ)
    (N : Fin K → Fin B → Matrix (Fin n) (Fin n) ℂ),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
    (∀ x a, (M x a).PosSemidef) ∧ (∀ y b, (N y b).PosSemidef) ∧
    (∀ x, ∑ a, M x a = 1) ∧ (∀ y, ∑ b, N y b = 1) ∧
    ∀ x y a b, (p x y a b : ℂ) = (ρ * tensor (M x a) (N y b)).trace

def LocalOn {X A K B : ℕ} (p : Behavior X A K B) (S : Finset (Fin K)) : Prop :=
  ∃ w : ((Fin X → Fin A) × (↥S → Fin B)) → ℝ,
    (∀ fg, 0 ≤ w fg) ∧ (∑ fg, w fg) = 1 ∧
    ∀ (x : Fin X) (y : ↥S) (a : Fin A) (b : Fin B),
      p x y.val a b = ∑ fg, if fg.1 x = a ∧ fg.2 y = b then w fg else 0

def SharpnessClaim : Prop :=
  ∀ (X A B : ℕ), 2 ≤ X → 2 ≤ A → 2 ≤ B →
    ∃ p : Behavior X A (settings X A) B,
      Quantum p ∧ ¬ LocalOn p Finset.univ ∧
        ∀ y : Fin (settings X A), LocalOn p (Finset.univ.erase y)

end SharpBellSettingBound
/- AI-assisted proof, author account: JoseBrox.
   Finite simultaneous perturbation of strictly positive weights. -/

set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace SharpBellSettingBound

/-- One step size works for every member of a finite family of zero-sum
    perturbations of a strictly positive probability vector. -/
theorem simultaneous_perturbation {I D : Type*} [Fintype I] [Fintype D]
    (w : I → ℝ) (u : D → I → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hu : ∀ d, ∑ i, u d i = 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ d, (∀ i, 0 ≤ w i + t * u d i) ∧
        ∑ i, (w i + t * u d i) = 1 := by
  classical
  let C : ℝ := ∑ d, ∑ i, |u d i| / w i
  have hn : ∀ d i, 0 ≤ |u d i| / w i := fun d i =>
    div_nonneg (abs_nonneg _) (hw i).le
  have hc : 0 ≤ C := Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun i _ => hn d i
  have hc1 : 0 < 1 + C := by linarith
  refine ⟨1 / (1 + C), div_pos zero_lt_one hc1, ?_, ?_⟩
  · apply (div_le_iff₀ hc1).2
    linarith
  · intro d
    constructor
    · intro i
      have hdi : |u d i| / w i ≤ C :=
        (Finset.single_le_sum (f := fun i => |u d i| / w i)
          (fun i _ => hn d i) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun d => ∑ i, |u d i| / w i)
            (fun d _ => Finset.sum_nonneg fun i _ => hn d i) (Finset.mem_univ d))
      have habs : |u d i| ≤ w i * C := by
        have h := (div_le_iff₀ (hw i)).1 hdi
        linarith only [h, mul_comm C (w i)]
      have hbound : |u d i| ≤ w i * (1 + C) := by
        nlinarith only [habs, hw i]
      have hneg : -(w i * (1 + C)) ≤ u d i := by
        linarith [neg_abs_le (u d i)]
      have hquot : -w i ≤ u d i / (1 + C) := by
        apply (le_div_iff₀ hc1).2
        linarith only [hneg, neg_mul (w i) (1 + C)]
      rw [one_div_mul_eq_div]
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hu, mul_zero, add_zero, hs]

/-- A common perturbation preserves membership in every projected convex hull
    whenever the direction can be represented by signed zero-sum weights. -/
theorem simultaneous_projected_locality {I D J : Type*}
    [Fintype I] [Fintype D]
    (w : I → ℝ) (u : D → I → ℝ)
    (v : D → I → J → ℝ) (q : D → J → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hu : ∀ d, ∑ i, u d i = 0)
    (hq : ∀ d j, q d j = ∑ i, (w i + u d i) * v d i j) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ d, ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i, z i) = 1 ∧
        ∀ j, (1 - t) * (∑ i, w i * v d i j) + t * q d j =
          ∑ i, z i * v d i j := by
  obtain ⟨t, ht, ht1, h⟩ := simultaneous_perturbation w u hw hs hu
  refine ⟨t, ht, ht1, fun d => ⟨fun i => w i + t * u d i, (h d).1, (h d).2, ?_⟩⟩
  intro j
  rw [hq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms simultaneous_perturbation
#print axioms simultaneous_projected_locality
end SharpBellSettingBound
/- AI-assisted proof, author account: JoseBrox.
   Projection of an indispensable saturation face spans every projected vertex. -/

set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace SharpBellSettingBound

theorem projected_saturation_span {I V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (v : I → V) (F : V →ₗ[ℝ] ℝ) (P : V →ₗ[ℝ] W)
    (hunique : ∀ L : V →ₗ[ℝ] ℝ, (∀ i, F (v i) = 0 → L (v i) = 0) →
      ∃ c : ℝ, ∀ i, L (v i) = c * F (v i))
    (hind : ∃ i j, P (v i) = P (v j) ∧ F (v i) ≠ F (v j)) :
    Submodule.span ℝ (Set.range fun i : {i : I // F (v i) = 0} => P (v i.val)) =
      Submodule.span ℝ (Set.range fun i => P (v i)) := by
  let S := Submodule.span ℝ (Set.range fun i : {i : I // F (v i) = 0} => P (v i.val))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.val, rfl⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    change P (v i) ∈ S
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).mp
    intro L hL
    obtain ⟨c, hc⟩ := hunique (L.comp P) (fun j hj =>
      (Submodule.mem_dualAnnihilator L).mp hL _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩))
    obtain ⟨a, b, hab, hne⟩ := hind
    have heq : c * F (v a) = c * F (v b) := by
      rw [← hc a, ← hc b]
      simp only [LinearMap.comp_apply, hab]
    have hc0 : c = 0 := by
      by_contra h
      exact hne (mul_left_cancel₀ h heq)
    simpa [hc0] using hc i

#print axioms projected_saturation_span
end SharpBellSettingBound
/- AI-assisted proof, author account: JoseBrox.
   Algebraic saturation/facet criterion for the Bell construction. -/

set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace SharpBellSettingBound

def Additive {X A : Type*} [Fintype X] (h : (X → A) → ℝ) : Prop :=
  ∃ (k : ℝ) (f : X → A → ℝ), ∀ a, h a = k + ∑ x, f x (a x)

def Minimizing {S Y : Type*} (ℓ : Y → S → ℝ) (a : S) (b : Y → Bool) : Prop :=
  ∀ y, if b y then ℓ y a ≤ 0 else 0 ≤ ℓ y a

def eval {S Y : Type*} [Fintype Y] (h : S → ℝ) (H : Y → S → ℝ)
    (a : S) (b : Y → Bool) : ℝ :=
  h a + ∑ y, if b y then H y a else 0

/-- The indispensable-facet criterion: the two hypotheses on additive
    functions imply uniqueness of the functional vanishing on the
    minimizing deterministic responses. -/
theorem saturation_uniqueness {X A Y : Type*} [Fintype X] [Fintype Y]
    (ℓ : Y → (X → A) → ℝ) (h : (X → A) → ℝ) (H : Y → (X → A) → ℝ)
    (hh : Additive h) (hH : ∀ y, Additive (H y))
    (htie : ∀ y f, Additive f → (∀ a, ℓ y a = 0 → f a = 0) →
      ∃ c : ℝ, ∀ a, f a = c * ℓ y a)
    (hmin : ∀ c : Y → ℝ, Additive (fun a => ∑ y, c y * min 0 (ℓ y a)) →
      ∃ k : ℝ, ∀ y, c y = k)
    (hzero : ∀ a b, Minimizing ℓ a b → eval h H a b = 0) :
    ∃ k : ℝ, (∀ y a, H y a = k * ℓ y a) ∧
      ∀ a, h a = -(k * ∑ y, min 0 (ℓ y a)) := by
  classical
  let b₀ (a : X → A) (y : Y) : Bool := decide (ℓ y a < 0)
  have hb₀ (a : X → A) : Minimizing ℓ a (b₀ a) := by
    intro y
    by_cases hlt : ℓ y a < 0
    · simpa [b₀, hlt] using hlt.le
    · simp [b₀, hlt, le_of_not_gt hlt]
  have hz (y : Y) (a : X → A) (ha : ℓ y a = 0) : H y a = 0 := by
    let b₁ := Function.update (b₀ a) y true
    have hb₁ : Minimizing ℓ a b₁ := by
      intro z
      by_cases he : z = y
      · subst z
        simp [b₁, ha]
      · simpa [b₁, Function.update_of_ne he] using hb₀ a z
    have e₀ := hzero a (b₀ a) (hb₀ a)
    have e₁ := hzero a b₁ hb₁
    unfold eval at e₀ e₁
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y)] at e₀ e₁
    have heq : (∑ z ∈ Finset.univ.erase y, if b₁ z then H z a else 0) =
        ∑ z ∈ Finset.univ.erase y, if b₀ a z then H z a else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      simp [b₁, Function.update_of_ne (Finset.ne_of_mem_erase hz)]
    rw [heq] at e₁
    simp [b₀, b₁, ha] at e₀ e₁
    linarith
  choose c hc using fun y => htie y (H y) (hH y) (hz y)
  have hrel (a : X → A) : h a + ∑ y, c y * min 0 (ℓ y a) = 0 := by
    have e := hzero a (b₀ a) (hb₀ a)
    unfold eval at e
    convert e using 2
    apply Finset.sum_congr rfl
    intro y _
    by_cases hn : ℓ y a < 0
    · simp [b₀, hn, min_eq_right hn.le, hc]
    · simp [b₀, hn, min_eq_left (le_of_not_gt hn)]
  have hneg : Additive (fun a => ∑ y, c y * min 0 (ℓ y a)) := by
    obtain ⟨k, f, hf⟩ := hh
    refine ⟨-k, fun x a => -f x a, ?_⟩
    intro a
    rw [Finset.sum_neg_distrib]
    linarith [hrel a, hf a]
  obtain ⟨k, hk⟩ := hmin c hneg
  refine ⟨k, fun y a => by rw [hc, hk], ?_⟩
  intro a
  have e := hrel a
  simp_rw [hk] at e
  rw [← Finset.mul_sum] at e
  linarith

#print axioms saturation_uniqueness
end SharpBellSettingBound

namespace SharpBellSettingBound

def cellCoeff {X A : Type*} [DecidableEq A] (J : Finset X) (c a : X → A) : ℝ :=
  (∑ x ∈ J, if a x = c x then (0 : ℝ) else 1) - 1

/-- The coefficient of a nonempty fixed-coordinate cell has the tie property.
    Fixed coordinates are compared against the cell's anchor; all other
    coordinates are free. -/
theorem cell_tie {X A : Type*} [Fintype X] [DecidableEq X] [DecidableEq A]
    (J : Finset X) (c : X → A) (hJ : J.Nonempty)
    (hA : ∀ a : A, ∃ b : A, b ≠ a)
    (f : (X → A) → ℝ) (hf : Additive f)
    (hz : ∀ a, cellCoeff J c a = 0 → f a = 0) :
    ∃ r : ℝ, ∀ a, f a = r * cellCoeff J c a := by
  classical
  obtain ⟨k, g, hg⟩ := hf
  have hup (a : X → A) (x : X) (b : A) :
      f (Function.update a x b) = f a + (g x b - g x (a x)) := by
    rw [hg, hg a]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
      ← Finset.sum_erase_add (f := fun z => g z (a z)) _ (Finset.mem_univ x)]
    have heq : (∑ z ∈ Finset.univ.erase x, g z (Function.update a x b z)) =
        ∑ z ∈ Finset.univ.erase x, g z (a z) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
    rw [heq, Function.update_self]
    ring
  have htie (x : X) (hx : x ∈ J) (b : A) (hb : b ≠ c x) :
      cellCoeff J c (Function.update c x b) = 0 := by
    unfold cellCoeff
    rw [← Finset.sum_erase_add _ _ hx]
    have heq : (∑ z ∈ J.erase x, if Function.update c x b z = c z then (0 : ℝ) else 1) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
    simp [heq, hb]
  have hfixed (x : X) (hx : x ∈ J) (b : A) (hb : b ≠ c x) :
      g x b - g x (c x) = -f c := by
    have H := hz _ (htie x hx b hb)
    rw [hup] at H
    linarith
  have hfree (x : X) (hx : x ∉ J) (b : A) : g x b - g x (c x) = 0 := by
    obtain ⟨j, hj⟩ := hJ
    obtain ⟨d, hd⟩ := hA (c j)
    let a := Function.update c j d
    have hxa : x ≠ j := by intro e; exact hx (e ▸ hj)
    have hzero : f a = 0 := hz _ (htie j hj d hd)
    have hcoeff : cellCoeff J c (Function.update a x b) = cellCoeff J c a := by
      unfold cellCoeff
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      have hzx : z ≠ x := by intro he; subst z; exact hx hz
      rw [Function.update_of_ne hzx]
    have H := hz _ (hcoeff.trans (htie j hj d hd))
    rw [hup, hzero, show a x = c x by simp [a, Function.update_of_ne hxa]] at H
    linarith
  refine ⟨-f c, fun a => ?_⟩
  have hdiff : f a = f c + ∑ x, (g x (a x) - g x (c x)) := by
    rw [hg, hg c, Finset.sum_sub_distrib]
    ring
  have hsum : (∑ x, (g x (a x) - g x (c x))) =
      ∑ x ∈ J, (-f c) * (if a x = c x then 0 else 1) := by
    rw [← Finset.sum_subset (f := fun x => g x (a x) - g x (c x)) (Finset.subset_univ J) (fun x _ hx => hfree x hx (a x))]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : a x = c x
    · simp [h]
    · simp [h, hfixed x hx (a x) h]
  rw [hdiff, hsum, ← Finset.mul_sum, cellCoeff]
  ring

#print axioms cell_tie
end SharpBellSettingBound

namespace SharpBellSettingBound

def cellMember {X A : Type*} (J : Finset X) (c a : X → A) : Prop :=
  ∀ x ∈ J, a x = c x

attribute [local instance] Classical.propDecidable

theorem cell_min {X A : Type*} [DecidableEq A] (J : Finset X) (c a : X → A) :
    min 0 (cellCoeff J c a) = if cellMember J c a then -1 else 0 := by
  classical
  by_cases h : cellMember J c a
  · have hs : (∑ x ∈ J, if a x = c x then (0 : ℝ) else 1) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      simp [h x hx]
    simp [cellCoeff, h, hs]
  · have h' : ∃ x ∈ J, a x ≠ c x := by
      by_contra hn
      apply h
      intro x hx
      by_contra he
      exact hn ⟨x, hx, he⟩
    obtain ⟨x, hx, hxc⟩ := h'
    have hs : 1 ≤ (∑ x ∈ J, if a x = c x then (0 : ℝ) else 1) := by
      simpa [hxc] using Finset.single_le_sum (f := fun z => if a z = c z then (0 : ℝ) else 1)
        (fun z _ => by split <;> norm_num) hx
    simp [h, min_eq_left (show 0 ≤ cellCoeff J c a from sub_nonneg.mpr hs)]

/-- An additive function constant on a full coordinate line in every direction
    is constant on the entire response grid. -/
theorem additive_constant_of_lines {X A : Type*} [Fintype X] [DecidableEq X]
    (f : (X → A) → ℝ) (hf : Additive f)
    (hline : ∀ x : X, ∃ a : X → A, ∀ b : A, f (Function.update a x b) = f a) :
    ∀ a b, f a = f b := by
  classical
  obtain ⟨k, g, hg⟩ := hf
  have hconst (x : X) (b c : A) : g x b = g x c := by
    obtain ⟨a, ha⟩ := hline x
    have hb := (ha b).trans (ha c).symm
    rw [hg, hg (Function.update a x c)] at hb
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
      ← Finset.sum_erase_add (f := fun z => g z (Function.update a x c z)) _ (Finset.mem_univ x)] at hb
    have heq : (∑ z ∈ Finset.univ.erase x, g z (Function.update a x b z)) =
        ∑ z ∈ Finset.univ.erase x, g z (Function.update a x c z) := by
      apply Finset.sum_congr rfl
      intro z hz
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
    rw [heq, Function.update_self, Function.update_self] at hb
    linarith
  intro a b
  rw [hg, hg b]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => hconst x (a x) (b x))

/-- Second facet criterion for a partition into fixed-coordinate cells,
    with at least one full coordinate line in each direction. -/
theorem cell_min_rigidity {X A Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq A] [Nonempty Y]
    (J : Y → Finset X) (c : Y → X → A)
    (hpart : ∀ a : X → A, ∃! y : Y, cellMember (J y) (c y) a)
    (hline : ∀ x : X, ∃ y : Y, x ∉ J y)
    (coeffs : Y → ℝ)
    (hadd : Additive (fun a => ∑ y, coeffs y * min 0 (cellCoeff (J y) (c y) a))) :
    ∃ k : ℝ, ∀ y, coeffs y = k := by
  classical
  let f (a : X → A) := ∑ y, coeffs y * min 0 (cellCoeff (J y) (c y) a)
  have heval (a : X → A) (y : Y) (hy : cellMember (J y) (c y) a) : f a = -coeffs y := by
    obtain ⟨z, hz, huniq⟩ := hpart a
    have hyz := huniq y hy
    unfold f
    rw [Finset.sum_eq_single y]
    · simp [cell_min, hy]
    · intro w _ hwy
      have hw : ¬ cellMember (J w) (c w) a := by
        intro h
        exact hwy ((huniq w h).trans hyz.symm)
      simp [cell_min, hw]
    · simp
  have hlines (x : X) : ∃ a : X → A, ∀ b : A, f (Function.update a x b) = f a := by
    obtain ⟨y, hy⟩ := hline x
    refine ⟨c y, fun b => ?_⟩
    have hmem : cellMember (J y) (c y) (Function.update (c y) x b) := by
      intro z hz
      have hzx : z ≠ x := by intro h; subst z; exact hy hz
      rw [Function.update_of_ne hzx]
    rw [heval _ y hmem, heval _ y (by intro z hz; rfl)]
  have hc := additive_constant_of_lines f hadd hlines
  let y₀ : Y := Classical.choice inferInstance
  refine ⟨coeffs y₀, fun y => ?_⟩
  have h := hc (c y) (c y₀)
  rw [heval _ y (by intro z hz; rfl), heval _ y₀ (by intro z hz; rfl)] at h
  linarith

#print axioms cell_min
#print axioms additive_constant_of_lines
#print axioms cell_min_rigidity
end SharpBellSettingBound
/- AI-assisted proof, author account: JoseBrox.
   Exact complex matrix checks for the two-qubit violations. -/

set_option autoImplicit false
open Matrix
open scoped BigOperators ComplexOrder
noncomputable section
namespace SharpBellSettingBound
abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ

def P : QMat := !![1, 0; 0, 0]
def Q : QMat := !![1/2, 1/2; 1/2, 1/2]
def Em : QMat := !![4/5, -2/5; -2/5, 1/5]
def Ep : QMat := !![4/5, 2/5; 2/5, 1/5]
def Es : QMat := !![1/5, -2/5; -2/5, 4/5]

theorem psd_of_projection {n : Type*} [Fintype n] (M : Matrix n n ℂ)
    (hh : Mᴴ = M) (hi : M * M = M) : M.PosSemidef := by
  simpa only [hh, hi] using Matrix.posSemidef_self_mul_conjTranspose M

/-- Each rational qubit effect and its complement are positive semidefinite. -/
theorem qubit_effects : ∀ M ∈ [P,Q,Em,Ep,Es], M.PosSemidef ∧ (1 - M).PosSemidef := by
  intro M hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> apply psd_of_projection <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P,Q,Em,Ep,Es, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.sub_apply, Matrix.conjTranspose_apply, Complex.star_def]

/-- Bell-state vector without the square-root normalization. -/
def phi (i : Fin 2 × Fin 2) : ℂ := if i.1 = i.2 then 1 else 0

def bellState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1/2 : ℝ) • Matrix.vecMulVec phi (star phi)

theorem bellState_psd : bellState.PosSemidef := by
  exact (Matrix.posSemidef_vecMulVec_self_star phi).smul (by norm_num)

theorem bellState_trace : bellState.trace = 1 := by
  norm_num [bellState, Matrix.trace, Matrix.diag, Matrix.vecMulVec, phi,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.star_def]

def qubitTensor (H E : QMat) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => H i.1 j.1 * E i.2 j.2

/-- For the Bell state the joint expectation is half the transpose product trace. -/
theorem bell_expectation (H E : QMat) :
    (bellState * qubitTensor H E).trace =
      (Hᵀ * E).trace / 2 := by
  simp [bellState, qubitTensor, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec,
    phi, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- Uniform rational violations, at the level of their reduced qubit expressions. -/
theorem qubit_cell_violation :
    ((1-P) * (1 : QMat)).trace / 2 + ((P-Q) * Em).trace / 2 +
      ((P+Q-1) * Ep).trace / 2 = (6/5 : ℂ) := by
  norm_num [P,Q,Em,Ep, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_two]

theorem qubit_two_setting_violation :
    1 - Q.trace / 2 + ((Q-P) * Em).trace / 2 + ((P+Q-1) * Es).trace / 2 =
      (-1/5 : ℂ) := by
  norm_num [P,Q,Em,Es, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_two]

#print axioms qubit_effects
#print axioms bellState_psd
#print axioms bellState_trace
#print axioms bell_expectation
#print axioms qubit_cell_violation
#print axioms qubit_two_setting_violation
end SharpBellSettingBound
