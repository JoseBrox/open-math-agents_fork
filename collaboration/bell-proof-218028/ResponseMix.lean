/- AI-assisted proof, author account: JoseBrox.
   Instantiate the abstract mixing argument in deterministic response coordinates. -/
import Coordinates

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace SharpBellSettingBound
attribute [local instance] Classical.propDecidable

theorem facet_response_mix {X A Y : Type*} [Fintype X] [Fintype A] [Fintype Y]
    [DecidableEq A] (a0 : X → A)
    (ell : Y → (X → A) → ℝ) (F : BC X A Y →ₗ[ℝ] ℝ)
    (hF : ∀ a b, F (vertex (a,b)) = eval (fun a => -(∑ y, min 0 (ell y a))) ell a b)
    (htie : ∀ y f, Additive f → (∀ a, ell y a = 0 → f a = 0) →
      ∃ c : ℝ, ∀ a, f a = c * ell y a)
    (hmin : ∀ c : Y → ℝ, Additive (fun a => ∑ y, c y * min 0 (ell y a)) →
      ∃ k : ℝ, ∀ y, c y = k)
    (hne : ∀ y, ∃ a, ell y a ≠ 0)
    (q : BC X A Y) (hqnorm : q none none = 1)
    (hqsum : ∀ y x, ∑ i : A, q y (some (x,i)) = q y none) (hq : F q < 0) :
    ∃ (w : {i : (X → A) × (Y → Bool) // F (vertex i) = 0} → ℝ) (t : ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ 0 < t ∧ t ≤ 1 ∧
      let p := (1-t) • (∑ i, w i • vertex i.val) + t • q
      ¬ ConvexDet vertex p ∧
      ∀ y, ConvexDet (fun i : {i : (X → A) × (Y → Bool) // F (vertex i) = 0} => del y (vertex i.val)) (del y p) := by
  classical
  have hvalid (v : (X → A) × (Y → Bool)) : 0 ≤ F (vertex v) := by
    obtain ⟨a,b⟩ := v
    rw [hF,eval]
    have h := Finset.sum_le_sum (s := Finset.univ) (f := fun y => min 0 (ell y a))
      (g := fun y => if b y then ell y a else 0) (fun y _ => by by_cases hb : b y <;> simp [hb, min_le_left, min_le_right])
    linarith
  have hsat (a : X → A) (b : Y → Bool) (hb : Minimizing ell a b) : F (vertex (a,b)) = 0 := by
    rw [hF,eval]
    have he : (∑ y, if b y then ell y a else 0) = ∑ y, min 0 (ell y a) := by
      apply Finset.sum_congr rfl
      intro y _
      have hy := hb y
      by_cases h : b y <;> simp [h] at hy ⊢
      · exact hy
      · exact hy
    rw [he]; ring
  have hsat0 : ∃ v, F (vertex v) = 0 := by
    refine ⟨(a0,fun y => decide (ell y a0 < 0)), hsat _ _ ?_⟩
    intro y; by_cases h : ell y a0 < 0 <;> simp [h, le_of_lt, le_of_not_gt]
  have hunique (L : BC X A Y →ₗ[ℝ] ℝ)
      (hzero : ∀ i, F (vertex i) = 0 → L (vertex i) = 0) :
      ∃ c : ℝ, ∀ i, L (vertex i) = c * F (vertex i) := by
    obtain ⟨h,H,hh,hH,hL⟩ := vertex_functional L
    have hz (a : X → A) (b : Y → Bool) (hb : Minimizing ell a b) : eval h H a b = 0 := by
      rw [← hL]; exact hzero _ (hsat a b hb)
    obtain ⟨k,hk,hg⟩ := saturation_uniqueness ell h H hh hH htie hmin hz
    refine ⟨k,fun ⟨a,b⟩ => ?_⟩
    rw [hL,hF,eval,eval,hg]
    simp_rw [hk]
    have he : (∑ y, if b y then k * ell y a else 0) = k * ∑ y, if b y then ell y a else 0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro y _; by_cases hb : b y <;> simp [hb]
    rw [he]; ring
  have hind (y : Y) : ∃ i j, del y (vertex i) = del y (vertex j) ∧ F (vertex i) ≠ F (vertex j) := by
    obtain ⟨a,ha⟩ := hne y
    refine ⟨(a,fun z => decide (z=y)),(a,fun _ => false),?_,?_⟩
    · ext z j
      cases z with
      | none => simp [del,vertex]
      | some z => by_cases h : z=y <;> simp [del,vertex,h]
    · rw [hF,hF,eval,eval]
      simp [Finset.sum_ite_eq,ha]
  have hnorm (y : Y) (v : (X → A) × (Y → Bool)) : normCoord (del y (vertex v)) = 1 := by
    simp [normCoord,del,vertex,alice]
  have hqn (y : Y) : normCoord (del y q) = 1 := by
    simp [normCoord,del,hqnorm]
  exact facet_mix vertex F del (fun _ => normCoord) q hvalid hsat0 hunique hind hnorm hqn (vertex_span a0 q hqsum) hq

#print axioms facet_response_mix
end SharpBellSettingBound
