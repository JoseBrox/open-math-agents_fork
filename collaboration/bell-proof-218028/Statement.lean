/- AI-assisted formalization, author account: JoseBrox.
   Statement for review: sharp-quantum-bell-setting-bound. -/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Complex.BigOperators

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
