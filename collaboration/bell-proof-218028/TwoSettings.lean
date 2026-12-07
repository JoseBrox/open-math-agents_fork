/- AI-assisted proof, author account: JoseBrox.
   Tie and minimum rigidity for the two-Alice-setting Bell family. -/
import BellCore
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace SharpBellSettingBound
attribute [local instance] Classical.propDecidable

abbrev NonzeroOutcome (A : Type*) (o : A) := {i : A // i ≠ o}
abbrev TwoCell (A : Type*) (o : A) := (NonzeroOutcome A o × NonzeroOutcome A o) ⊕ Unit

def response2 {A : Type*} (a b : A) : Fin 2 → A := ![a,b]

@[simp] theorem response2_zero {A : Type*} (a b : A) : response2 a b 0 = a := rfl
@[simp] theorem response2_one {A : Type*} (a b : A) : response2 a b 1 = b := rfl

theorem response2_eta {A : Type*} (a : Fin 2 → A) : response2 (a 0) (a 1) = a := by
  funext i; fin_cases i <;> rfl

lemma additive_rectangle {A : Type*} (o : A) (f : (Fin 2 → A) → ℝ) (hf : Additive f) (a b : A) :
    f (response2 a b) = f (response2 a o) + f (response2 o b) - f (response2 o o) := by
  obtain ⟨k,g,hg⟩ := hf
  simp only [hg, Fin.sum_univ_two, response2, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

def ind {A : Type*} [DecidableEq A] (a b : A) : ℝ := if a = b then 1 else 0

def twoCoeff {A : Type*} [DecidableEq A] (o : A) (y : TwoCell A o) (a : Fin 2 → A) : ℝ :=
  match y with
  | Sum.inl ij => - ind (a 0) ij.1.val + ind (a 1) ij.2.val
  | Sum.inr _ => 1 - ind (a 0) o - ind (a 1) o

theorem two_tie {A : Type*} [DecidableEq A] (o : A) (_hA : ∃ a : A, a ≠ o)
    (y : TwoCell A o) (f : (Fin 2 → A) → ℝ) (hf : Additive f)
    (hz : ∀ a, twoCoeff o y a = 0 → f a = 0) :
    ∃ r : ℝ, ∀ a, f a = r * twoCoeff o y a := by
  classical
  cases y with
  | inl ij =>
    obtain ⟨i,j⟩ := ij
    have hi := i.property
    have hj := j.property
    have h00 : f (response2 o o) = 0 := hz _ (by simp [twoCoeff, ind, Ne.symm hi, Ne.symm hj])
    have hrow (a : A) (ha : a ≠ i.val) : f (response2 a o) = 0 :=
      hz _ (by simp [twoCoeff, ind, ha, Ne.symm hj])
    have hcol (b : A) (hb : b ≠ j.val) : f (response2 o b) = 0 :=
      hz _ (by simp [twoCoeff, ind, hb, Ne.symm hi])
    have hij : f (response2 i.val j.val) = 0 := hz _ (by norm_num [twoCoeff, ind])
    have he := additive_rectangle o f hf i.val j.val
    refine ⟨f (response2 o j.val), fun a => ?_⟩
    rw [← response2_eta a, additive_rectangle o f hf]
    by_cases hr : a 0 = i.val <;> by_cases hc : a 1 = j.val
    · simp [twoCoeff, ind, hr, hc, h00]; linarith
    · simp [twoCoeff, ind, hr, hc, h00, hcol _ hc]; linarith
    · simp [twoCoeff, ind, hr, hc, h00, hrow _ hr]
    · simp [twoCoeff, ind, hr, hc, h00, hrow _ hr, hcol _ hc]
  | inr u =>
    have hrow (a : A) (ha : a ≠ o) : f (response2 a o) = 0 :=
      hz _ (by norm_num [twoCoeff, ind, ha])
    have hcol (b : A) (hb : b ≠ o) : f (response2 o b) = 0 :=
      hz _ (by norm_num [twoCoeff, ind, hb])
    refine ⟨-f (response2 o o), fun a => ?_⟩
    rw [← response2_eta a, additive_rectangle o f hf]
    by_cases hr : a 0 = o <;> by_cases hc : a 1 = o <;>
      simp [twoCoeff, ind, hr, hc, hrow, hcol]

lemma two_min_pair {A : Type*} [DecidableEq A] (o : A)
    (i j : NonzeroOutcome A o) (a b : A) :
    min 0 (twoCoeff o (Sum.inl (i,j)) (response2 a b)) =
      -ind a i.val + ind a i.val * ind b j.val := by
  by_cases ha : a = i.val <;> by_cases hb : b = j.val <;>
    norm_num [twoCoeff, ind, ha, hb]

lemma two_min_star {A : Type*} [DecidableEq A] (o : A) (a b : A) :
    min 0 (twoCoeff o (Sum.inr ()) (response2 a b)) = - ind a o * ind b o := by
  by_cases ha : a = o <;> by_cases hb : b = o <;>
    norm_num [twoCoeff, ind, ha, hb]

theorem two_min_rigidity {A : Type*} [Fintype A] [DecidableEq A] (o : A)
    (c : TwoCell A o → ℝ)
    (hadd : Additive (fun a => ∑ y, c y * min 0 (twoCoeff o y a))) :
    ∃ k : ℝ, ∀ y, c y = k := by
  classical
  refine ⟨c (Sum.inr ()), fun y => ?_⟩
  cases y with
  | inr u => cases u; rfl
  | inl ij =>
    obtain ⟨i,j⟩ := ij
    have e := additive_rectangle o _ hadd i.val j.val
    have hp (p : NonzeroOutcome A o × NonzeroOutcome A o) (a b : A) :
        min 0 (twoCoeff o (Sum.inl p) (response2 a b)) =
          -ind a p.1.val + ind a p.1.val * ind b p.2.val := by
      cases p with | mk i j => exact two_min_pair o i j a b
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, hp] at e
    have hd : (default : Unit) = () := rfl
    rw [hd] at e
    simp only [two_min_star] at e
    -- Move all four sums to a single mixed difference.
    have hdiff : (∑ p : NonzeroOutcome A o × NonzeroOutcome A o,
        c (Sum.inl p) * ((-ind i.val p.1.val + ind i.val p.1.val * ind j.val p.2.val) -
          (-ind i.val p.1.val + ind i.val p.1.val * ind o p.2.val) -
          (-ind o p.1.val + ind o p.1.val * ind j.val p.2.val) +
          (-ind o p.1.val + ind o p.1.val * ind o p.2.val))) = c (Sum.inr ()) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hi := i.property
      have hj := j.property
      simp only [mul_add, Finset.sum_add_distrib] at e
      have hi0 : ind i.val o = 0 := if_neg hi
      have hj0 : ind j.val o = 0 := if_neg hj
      have h00 : ind o o = 1 := if_pos rfl
      rw [hi0, hj0, h00] at e
      simp only [neg_zero, zero_mul, mul_zero, add_zero, one_mul, neg_mul, mul_one] at e
      linarith
    have hval : (∑ p : NonzeroOutcome A o × NonzeroOutcome A o,
        c (Sum.inl p) * ((-ind i.val p.1.val + ind i.val p.1.val * ind j.val p.2.val) -
          (-ind i.val p.1.val + ind i.val p.1.val * ind o p.2.val) -
          (-ind o p.1.val + ind o p.1.val * ind j.val p.2.val) +
          (-ind o p.1.val + ind o p.1.val * ind o p.2.val))) = c (Sum.inl (i,j)) := by
      rw [Finset.sum_eq_single (i,j)]
      · norm_num [ind, Ne.symm i.property, Ne.symm j.property]
      · intro p _ hp
        have hp' : i.val ≠ p.1.val ∨ j.val ≠ p.2.val := by
          by_contra hn
          push Not at hn
          exact hp (Prod.ext (Subtype.ext hn.1.symm) (Subtype.ext hn.2.symm))
        rcases hp' with h|h <;> simp [ind, h, Ne.symm p.1.property, Ne.symm p.2.property]
      · simp
    exact hval.symm.trans hdiff

theorem two_card (m : ℕ) :
    Fintype.card (TwoCell (Fin (m+2)) (0 : Fin (m+2))) = (m+2)^2 - 2*(m+1) := by
  classical
  have h := Fintype.card_subtype_compl (fun i : Fin (m+2) => i = 0)
  have hs : Fintype.card {i : Fin (m+2) // i = 0} = 1 := by
    let e : {i : Fin (m+2) // i = 0} ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨0,rfl⟩,
        left_inv := fun a => Subtype.ext a.property.symm, right_inv := fun _ => rfl }
    simpa using Fintype.card_congr e
  simp only [hs, Fintype.card_fin] at h
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  change Fintype.card {i : Fin (m+2) // ¬ i = 0} * Fintype.card {i : Fin (m+2) // ¬ i = 0} + 1 = _
  rw [h]
  have e : m+2-1=m+1 := by omega
  rw [e]
  have he : (m+2)^2 = (m+1)*(m+1)+1+2*(m+1) := by ring
  omega

#print axioms two_tie
#print axioms two_min_rigidity
#print axioms two_card
end SharpBellSettingBound
