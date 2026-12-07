/- AI-assisted proof, author account: JoseBrox.
   Finite simultaneous perturbation of strictly positive weights. -/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Span.Basic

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
