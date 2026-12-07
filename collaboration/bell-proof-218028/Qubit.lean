/- AI-assisted proof, author account: JoseBrox.
   Exact complex matrix checks for the two-qubit violations. -/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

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
