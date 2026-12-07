/- AI-assisted proof, author account: JoseBrox.
   From indispensable saturation span to an explicit simultaneous convex mixture. -/
import BellCore

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace SharpBellSettingBound
attribute [local instance] Classical.propDecidable

def ConvexDet {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
    (v : I → V) (p : V) : Prop :=
  ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∑ i, w i • v i = p

theorem facet_mix {I D V W : Type*} [Fintype I] [Fintype D]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (v : I → V) (F : V →ₗ[ℝ] ℝ) (P : D → V →ₗ[ℝ] W)
    (ν : D → W →ₗ[ℝ] ℝ) (q : V)
    (hvalid : ∀ i, 0 ≤ F (v i)) (hsat : ∃ i, F (v i) = 0)
    (hunique : ∀ L : V →ₗ[ℝ] ℝ, (∀ i, F (v i) = 0 → L (v i) = 0) →
      ∃ c : ℝ, ∀ i, L (v i) = c * F (v i))
    (hind : ∀ d, ∃ i j, P d (v i) = P d (v j) ∧ F (v i) ≠ F (v j))
    (hnorm : ∀ d i, ν d (P d (v i)) = 1)
    (hqnorm : ∀ d, ν d (P d q) = 1)
    (hqspan : q ∈ Submodule.span ℝ (Set.range v)) (hq : F q < 0) :
    ∃ (w : {i : I // F (v i) = 0} → ℝ) (t : ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ 0 < t ∧ t ≤ 1 ∧
      let p := (1-t) • (∑ i, w i • v i.val) + t • q
      ¬ ConvexDet v p ∧
      ∀ d, ConvexDet (fun i : {i : I // F (v i) = 0} => P d (v i.val)) (P d p) := by
  classical
  let S := {i : I // F (v i) = 0}
  have : Nonempty S := ⟨⟨hsat.choose,hsat.choose_spec⟩⟩
  let w : S → ℝ := fun _ => 1 / Fintype.card S
  have hw (i : S) : 0 < w i := by
    have hc : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
    exact div_pos zero_lt_one hc
  have hs : ∑ i, w i = 1 := by
    have hc : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [w, hc]
  have hspan (d : D) : P d q ∈ Submodule.span ℝ (Set.range (fun i : S => P d (v i.val))) := by
    rw [projected_saturation_span v F (P d) hunique (hind d)]
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hqspan
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    exact ⟨c, by rw [← hc]; simp⟩
  choose c hc using fun d => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan d)
  have hcs (d : D) : ∑ i, c d i = 1 := by
    have e := congrArg (ν d) (hc d)
    simpa [map_sum, map_smul, hnorm, hqnorm] using e
  let u (d : D) (i : S) := c d i - w i
  have hu (d : D) : ∑ i, u d i = 0 := by simp [u, Finset.sum_sub_distrib, hcs, hs]
  obtain ⟨t,ht,ht1,hpert⟩ := simultaneous_perturbation w u hw hs hu
  refine ⟨w,t,fun i => (hw i).le,hs,ht,ht1,?_⟩
  dsimp only
  constructor
  · intro ⟨z,hz,hzs,he⟩
    have hnonneg : 0 ≤ F (∑ i, z i • v i) := by
      rw [map_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using mul_nonneg (hz i) (hvalid i)
    rw [he, map_add, map_smul, map_smul, map_sum] at hnonneg
    have hzero : (∑ i : S, F (w i • v i.val)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [i.property]
    rw [hzero] at hnonneg
    simp at hnonneg
    exact (not_le_of_gt (mul_pos ht (neg_pos.mpr hq))) (by linarith only [hnonneg])
  · intro d
    refine ⟨fun i => w i + t * u d i,(hpert d).1,(hpert d).2,?_⟩
    rw [map_add, map_smul, map_smul, map_sum, ← hc d]
    simp only [map_smul, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_smul]
    congr 1
    dsimp [u]
    ring

#print axioms facet_mix
end SharpBellSettingBound
