/- AI-assisted proof, author account: JoseBrox.
   Disjoint cyclic lines and residual singleton cells with the required count. -/
import BellCore
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.Basic

set_option autoImplicit false
noncomputable section
namespace SharpBellSettingBound
attribute [local instance] Classical.propDecidable

def nextIndex {n : ℕ} (i : Fin (n+3)) : Fin (n+3) := i + 1

theorem next_ne {n : ℕ} (i : Fin (n+3)) : nextIndex i ≠ i := by
  intro h
  have h' : i + 1 = i + 0 := by simpa [nextIndex] using h
  exact one_ne_zero (add_left_cancel h')

theorem next_next_ne {n : ℕ} (i : Fin (n+3)) : nextIndex (nextIndex i) ≠ i := by
  intro h
  have h' : i + (1+1) = i + 0 := by simpa [nextIndex, add_assoc] using h
  have e : (1+1 : Fin (n+3)) = 0 := add_left_cancel h'
  have hv := congrArg Fin.val e
  change 2 % (n+3) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

theorem next_injective {n : ℕ} : Function.Injective (@nextIndex n) := by
  intro i j h
  exact add_right_cancel h

-- The successor is fixed to 1; the free coordinate is i. All other coordinates are 0.
def lineAnchor {n m : ℕ} (i : Fin (n+3)) : Fin (n+3) → Fin (m+2) :=
  fun j => if j = nextIndex i then 1 else 0

def linePoint {n m : ℕ} (i : Fin (n+3)) (b : Fin (m+2)) : Fin (n+3) → Fin (m+2) :=
  Function.update (lineAnchor i) i b

theorem linePoint_injective {n m : ℕ} : Function.Injective
    (fun p : Fin (n+3) × Fin (m+2) => linePoint p.1 p.2) := by
  intro p r h
  have hij : p.1 = r.1 := by
    by_contra hn
    have htest (i j : Fin (n+3)) (b c : Fin (m+2))
        (hne : i ≠ j) (hnj : nextIndex i ≠ j) : linePoint i b ≠ linePoint j c := by
      intro he
      have e := congrFun he (nextIndex i)
      have hnnext : nextIndex i ≠ nextIndex j := fun hh => hne (next_injective hh)
      simp [linePoint, Function.update_of_ne (next_ne i), Function.update_of_ne hnj,
        lineAnchor, hnnext] at e
    by_cases hnj : nextIndex p.1 = r.1
    · have hnr : nextIndex r.1 ≠ p.1 := by
        rw [← hnj]
        exact next_next_ne p.1
      exact htest r.1 p.1 r.2 p.2 (fun he => hn he.symm) hnr h.symm
    · exact htest p.1 r.1 p.2 r.2 hn hnj h
  have hb := congrFun h p.1
  change linePoint p.1 p.2 p.1 = linePoint r.1 r.2 p.1 at hb
  rw [← hij] at hb
  simp [linePoint] at hb
  exact Prod.ext hij hb

def InLine {n m : ℕ} (a : Fin (n+3) → Fin (m+2)) : Prop :=
  ∃ p : Fin (n+3) × Fin (m+2), linePoint p.1 p.2 = a

abbrev CyclicCell (n m : ℕ) := Fin (n+3) ⊕ { a : Fin (n+3) → Fin (m+2) // ¬ InLine a }

def cyclicFixed {n m : ℕ} : CyclicCell n m → Finset (Fin (n+3))
  | Sum.inl i => Finset.univ.erase i
  | Sum.inr _ => Finset.univ

def cyclicAnchor {n m : ℕ} : CyclicCell n m → Fin (n+3) → Fin (m+2)
  | Sum.inl i => lineAnchor i
  | Sum.inr a => a.val

theorem cyclic_line_member {n m : ℕ} (i : Fin (n+3)) (a : Fin (n+3) → Fin (m+2)) :
    cellMember (cyclicFixed (Sum.inl i : CyclicCell n m)) (cyclicAnchor (Sum.inl i)) a ↔
    linePoint i (a i) = a := by
  constructor
  · intro hm
    funext j
    by_cases hj : j = i
    · subst j; simp [linePoint]
    · rw [linePoint, Function.update_of_ne hj]
      exact (hm j (by simp [cyclicFixed, hj])).symm
  · intro h j hj
    have hne : j ≠ i := by simpa [cyclicFixed] using hj
    have he := congrFun h j
    simpa [linePoint, Function.update_of_ne hne, cyclicAnchor] using he.symm

theorem cyclic_singleton_member {n m : ℕ} (r : {a : Fin (n+3) → Fin (m+2) // ¬ InLine a})
    (a : Fin (n+3) → Fin (m+2)) :
    cellMember (cyclicFixed (Sum.inr r)) (cyclicAnchor (Sum.inr r)) a ↔ a = r.val := by
  constructor
  · intro h; funext j; exact h j (by simp [cyclicFixed])
  · rintro rfl j hj; rfl

theorem cyclic_partition {n m : ℕ} (a : Fin (n+3) → Fin (m+2)) :
    ∃! y : CyclicCell n m, cellMember (cyclicFixed y) (cyclicAnchor y) a := by
  classical
  by_cases h : InLine a
  · obtain ⟨⟨i,b⟩, h⟩ := h
    have hb : b = a i := by
      have e := congrFun h i
      simpa [linePoint] using e
    subst b
    refine ⟨Sum.inl i, (cyclic_line_member i a).mpr h, ?_⟩
    intro y hy
    cases y with
    | inl j =>
      have e := (cyclic_line_member j a).mp hy
      have p := @linePoint_injective n m (j,a j) (i,a i) (e.trans h.symm)
      exact congrArg Sum.inl (congrArg Prod.fst p)
    | inr r =>
      have e := (cyclic_singleton_member r a).mp hy
      exact False.elim (r.property ⟨(i,a i), h.trans e⟩)
  · refine ⟨Sum.inr ⟨a,h⟩, ?_, ?_⟩
    · exact (cyclic_singleton_member ⟨a,h⟩ a).mpr rfl
    · intro y hy
      cases y with
      | inl i => exact False.elim (h ⟨(i,a i), (cyclic_line_member i a).mp hy⟩)
      | inr r => exact congrArg Sum.inr (Subtype.ext ((cyclic_singleton_member r a).mp hy).symm)

theorem cyclic_card (n m : ℕ) :
    Fintype.card (CyclicCell n m) = (m+2)^(n+3) - (n+3)*(m+1) := by
  classical
  let e : (Fin (n+3) × Fin (m+2)) ≃ {a : Fin (n+3) → Fin (m+2) // InLine a} :=
    Equiv.ofBijective (fun p => ⟨linePoint p.1 p.2, ⟨p,rfl⟩⟩)
      ⟨fun p q h => linePoint_injective (congrArg Subtype.val h),
       fun ⟨a,p,h⟩ => ⟨p,Subtype.ext h⟩⟩
  have he := Fintype.card_congr e
  simp at he
  have ht := Fintype.card_subtype_compl (@InLine n m)
  simp only [Fintype.card_fun, Fintype.card_fin, ← he] at ht
  have hle : (n+3)*(m+2) ≤ (m+2)^(n+3) := by
    have hp := Fintype.card_le_of_injective (fun p : Fin (n+3) × Fin (m+2) => linePoint p.1 p.2) linePoint_injective
    simpa [Fintype.card_fun] using hp
  rw [Fintype.card_sum, Fintype.card_fin, ht]
  have hmul : (n+3)*(m+2) = (n+3)*(m+1)+(n+3) := by ring
  omega

theorem cyclic_fixed_nonempty {n m : ℕ} (y : CyclicCell n m) : (cyclicFixed y).Nonempty := by
  cases y with
  | inl i => exact ⟨nextIndex i, by simp [cyclicFixed, next_ne]⟩
  | inr a => exact ⟨0, by simp [cyclicFixed]⟩

#print axioms cyclic_partition
#print axioms cyclic_card
#print axioms cyclic_fixed_nonempty
end SharpBellSettingBound
