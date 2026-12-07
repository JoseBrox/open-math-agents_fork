/- AI-assisted proof, author account: JoseBrox.
   Projection of an indispensable saturation face spans every projected vertex. -/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Real.Basic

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
