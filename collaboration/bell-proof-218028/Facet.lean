/- AI-assisted proof, author account: JoseBrox.
   Algebraic saturation/facet criterion for the Bell construction. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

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
