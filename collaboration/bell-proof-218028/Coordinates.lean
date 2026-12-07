/- AI-assisted proof, author account: JoseBrox.
   Augmented binary-Bob response coordinates and their linear span. -/
import BellCore
import FacetMix
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Option

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace SharpBellSettingBound
attribute [local instance] Classical.propDecidable

abbrev AC (X A : Type*) := Option (X × A) → ℝ
abbrev BC (X A Y : Type*) := Option Y → AC X A

def alice {X A : Type*} [DecidableEq A] (a : X → A) : AC X A
  | none => 1
  | some (x,i) => if a x = i then 1 else 0

def col {X A Y : Type*} [DecidableEq Y] (y : Option Y) : AC X A →ₗ[ℝ] BC X A Y where
  toFun := fun u => Pi.single y u
  map_add' := by intro u v; ext z j; by_cases h : z = y <;> simp [Pi.single_apply, h]
  map_smul' := by intro c u; ext z j; by_cases h : z = y <;> simp [Pi.single_apply, h]

def vertex {X A Y : Type*} [DecidableEq A] (a : (X → A) × (Y → Bool)) : BC X A Y
  | none => alice a.1
  | some y => if a.2 y then alice a.1 else 0

def del {X A Y : Type*} [DecidableEq Y] (y : Y) : BC X A Y →ₗ[ℝ] BC X A Y where
  toFun := fun v z => if z = some y then 0 else v z
  map_add' := by intro v w; ext z j; by_cases h : z = some y <;> simp [h]
  map_smul' := by intro c v; ext z j; by_cases h : z = some y <;> simp [h]

def normCoord {X A Y : Type*} : BC X A Y →ₗ[ℝ] ℝ where
  toFun := fun u => u none none
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem alice_expansion {X A : Type*} [Fintype X] [DecidableEq X] [DecidableEq A] (a : X → A) :
    alice a = Pi.single none 1 + ∑ x : X, Pi.single (some (x,a x)) 1 := by
  ext j
  cases j with
  | none => simp [alice, Finset.sum_apply, Pi.single_apply]
  | some p =>
    obtain ⟨x,i⟩ := p
    simp only [alice, Pi.add_apply, Finset.sum_apply, Pi.single_apply, Option.some_ne_none, if_false, zero_add, Option.some.injEq, Prod.mk.injEq]
    rw [Finset.sum_eq_single x]
    · simp [eq_comm]
    · intro z _ h; simp [h.symm]
    · simp

theorem alice_linear_additive {X A : Type*} [Fintype X] [DecidableEq A]
    (L : AC X A →ₗ[ℝ] ℝ) : Additive (fun a => L (alice a)) := by
  classical
  refine ⟨L (Pi.single none 1), fun x i => L (Pi.single (some (x,i)) 1), fun a => ?_⟩
  change L (alice a) = _
  rw [alice_expansion, map_add, map_sum]

theorem additive_alice_linear {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (f : (X → A) → ℝ) (hf : Additive f) :
    ∃ L : AC X A →ₗ[ℝ] ℝ, ∀ a, L (alice a) = f a := by
  classical
  obtain ⟨k,g,hg⟩ := hf
  let L : AC X A →ₗ[ℝ] ℝ := k • LinearMap.proj none +
    ∑ x : X, ∑ i : A, g x i • LinearMap.proj (some (x,i))
  refine ⟨L, fun a => ?_⟩
  rw [hg]
  simp [L, LinearMap.sum_apply, alice, mul_ite, Finset.sum_ite_eq']

theorem vertex_expansion {X A Y : Type*} [Fintype Y] [DecidableEq A] [DecidableEq Y]
    (a : X → A) (b : Y → Bool) :
    vertex (a,b) = col none (alice a) + ∑ y : Y, if b y then col (some y) (alice a) else 0 := by
  ext z j
  cases z with
  | none =>
    simp [vertex, col, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : b y <;> simp [h]
  | some z =>
    simp only [vertex, col, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply,
      Pi.single_apply, Option.some_ne_none, if_false, Pi.zero_apply, zero_add]
    rw [Finset.sum_eq_single z]
    · by_cases h : b z <;> simp [h]
    · intro y _ h; by_cases hb : b y <;> simp [hb, h.symm]
    · simp

theorem vertex_functional {X A Y : Type*} [Fintype X] [Fintype Y] [DecidableEq A]
    (L : BC X A Y →ₗ[ℝ] ℝ) :
    ∃ (h : (X → A) → ℝ) (H : Y → (X → A) → ℝ), Additive h ∧ (∀ y, Additive (H y)) ∧
      ∀ a b, L (vertex (a,b)) = eval h H a b := by
  classical
  let h := fun a : X → A => L (col (none : Option Y) (alice a))
  let H := fun y : Y => fun a : X → A => L (col (some y) (alice a))
  refine ⟨h,H,alice_linear_additive (L.comp (col none)),fun y => alice_linear_additive (L.comp (col (some y))),?_⟩
  intro a b
  rw [vertex_expansion, map_add, map_sum]
  unfold eval
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases hb : b y <;> simp [hb,H]

theorem additive_facet_linear {X A Y : Type*} [Fintype X] [Fintype A] [Fintype Y] [DecidableEq A]
    (g : (X → A) → ℝ) (ell : Y → (X → A) → ℝ)
    (hg : Additive g) (hell : ∀ y, Additive (ell y)) :
    ∃ F : BC X A Y →ₗ[ℝ] ℝ, ∀ a b, F (vertex (a,b)) = eval g ell a b := by
  classical
  obtain ⟨L,hL⟩ := additive_alice_linear g hg
  choose Ls hLs using fun y => additive_alice_linear (ell y) (hell y)
  let F : BC X A Y →ₗ[ℝ] ℝ := L.comp (LinearMap.proj none) + ∑ y, (Ls y).comp (LinearMap.proj (some y))
  refine ⟨F, fun a b => ?_⟩
  simp only [F, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply, vertex, hL, eval]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases hb : b y <;> simp [hb,hLs]

theorem alice_span {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A] (a0 : X → A)
    (u : AC X A) (hu : ∀ x, ∑ i : A, u (some (x,i)) = u none) :
    u ∈ Submodule.span ℝ (Set.range (@alice X A _)) := by
  classical
  let S := Submodule.span ℝ (Set.range (@alice X A _))
  have he (a : X → A) : alice a ∈ S := Submodule.subset_span ⟨a,rfl⟩
  let w := u none • alice a0 + ∑ x : X, ∑ i : A,
    u (some (x,i)) • (alice (Function.update a0 x i) - alice a0)
  have hw : w ∈ S := S.add_mem (S.smul_mem _ (he _))
    (Submodule.sum_mem S fun x _ => Submodule.sum_mem S fun i _ => S.smul_mem _ (S.sub_mem (he _) (he _)))
  suffices h : w = u from h ▸ hw
  ext z
  cases z with
  | none => simp [w,alice,Finset.sum_apply]
  | some p =>
    obtain ⟨x,i⟩ := p
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply, alice]
    rw [Finset.sum_eq_single x]
    · simp only [Function.update_self, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu]
      simp [mul_ite, Finset.sum_ite_eq']
    · intro y _ hxy
      apply Finset.sum_eq_zero
      intro b _
      simp [Function.update_of_ne (Ne.symm hxy)]
    · simp

theorem vertex_span {X A Y : Type*} [Fintype X] [Fintype A] [Fintype Y] [DecidableEq A]
    (a0 : X → A) (u : BC X A Y) (hu : ∀ y x, ∑ i : A, u y (some (x,i)) = u y none) :
    u ∈ Submodule.span ℝ (Set.range (@vertex X A Y _)) := by
  classical
  let S := Submodule.span ℝ (Set.range (@vertex X A Y _))
  have hv (a : X → A) (b : Y → Bool) : vertex (a,b) ∈ S := Submodule.subset_span ⟨(a,b),rfl⟩
  have hcol (y : Option Y) (a : X → A) : col y (alice a) ∈ S := by
    cases y with
    | none =>
      have h : col (none : Option Y) (alice a) = vertex (a,fun _ => false) := by
        ext z j; cases z <;> simp [col,vertex,Pi.single_apply]
      rw [h]; exact hv _ _
    | some y =>
      have h : col (some y) (alice a) = vertex (a,fun z => decide (z=y)) - vertex (a,fun _ => false) := by
        ext z j
        cases z with
        | none => simp [col,vertex,Pi.single_apply]
        | some z => by_cases h : z=y <;> simp [col,vertex,Pi.single_apply,h]
      rw [h]; exact S.sub_mem (hv _ _) (hv _ _)
  have hcols (y : Option Y) : col y (u y) ∈ S := by
    have h := alice_span a0 (u y) (hu y)
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
    rw [← hc,map_sum]
    exact Submodule.sum_mem S fun a _ => by rw [map_smul]; exact S.smul_mem _ (hcol y a)
  have he : u = ∑ y : Option Y, col y (u y) := by
    ext z j
    cases z with
    | none => simp [col,Finset.sum_apply]
    | some z =>
      simp [col,Finset.sum_apply]
      rw [Finset.sum_eq_single z]
      · simp
      · intro y _ h; simp [h.symm]
      · simp
  rw [he]
  exact Submodule.sum_mem S fun y _ => hcols y

#print axioms vertex_functional
#print axioms additive_facet_linear
#print axioms alice_span
#print axioms vertex_span
end SharpBellSettingBound
