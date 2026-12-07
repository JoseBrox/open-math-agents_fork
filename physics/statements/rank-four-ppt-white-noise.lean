/- AI-assisted proof. Known consequence of Cianciaruso, Bromley and Adesso,
npj Quantum Information 2, 16030 (2016), doi:10.1038/npjqi.2016.30.
Author account: JoseBrox. -/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.BigOperators

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder
noncomputable section
namespace RankFourPPTWhiteNoise
abbrev Bits := Fin 2 × Fin 2 × Fin 2
abbrev Pair := Fin 2 × Fin 2
abbrev Density := Matrix Bits Bits ℂ

def partialTranspose (r : Fin 3) (A : Density) : Density := fun i j =>
  if r = 0 then A (j.1, i.2) (i.1, j.2)
  else if r = 1 then A (i.1, j.2.1, i.2.2) (j.1, i.2.1, j.2.2)
  else A (i.1, i.2.1, j.2.2) (j.1, j.2.1, i.2.2)

def PPT (A : Density) : Prop := A.PosSemidef ∧ A.trace = 1 ∧
  ∀ r : Fin 3, (partialTranspose r A).PosSemidef

def unitQ (v : Fin 2 → ℂ) : Prop := ∑ b : Fin 2, Complex.normSq (v b) = 1

def pureProd (a b c : Fin 2 → ℂ) : Density := fun i j =>
  (a i.1 * b i.2.1 * c i.2.2) * star (a j.1 * b j.2.1 * c j.2.2)

def FullySeparable (A : Density) : Prop :=
  ∃ (N : ℕ) (p : Fin N → ℝ) (a b c : Fin N → Fin 2 → ℂ),
    (∀ m, 0 ≤ p m) ∧ (∑ m : Fin N, p m) = 1 ∧
    (∀ m, unitQ (a m) ∧ unitQ (b m) ∧ unitQ (c m)) ∧
    A = ∑ m : Fin N, (p m : ℂ) • pureProd (a m) (b m) (c m)

def targetNoise (A : Density) : Density :=
  (↑(1 / Real.sqrt 2) : ℂ) • A + (↑((1 - 1 / Real.sqrt 2) / 8) : ℂ) • (1 : Density)

/-- Negative answer to the catalogue's universal question. -/
theorem rank_four_ppt_white_noise : ∃ A : Density, PPT A ∧ A.rank = 4 ∧ ¬ FullySeparable (targetNoise A) := by
  sorry

end RankFourPPTWhiteNoise
