/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagramConstruction

/-!
# Actual finite columns of a weighted negative-cyclic product model

Width k keeps exactly the columns i<k, with factors G(p+i)^(n-2i).
The differential is the restriction of the existing d+uε formula. Its
component in column i depends only on columns i and i-1; consequently the
full product projection intertwines the differentials. The finite columns
form a cochain complex because the full product differential squares to
zero. No homology or inverse-limit outcome is an input.

Zero extension is a section on underlying modules. It is used to prove
epimorphy of the quotient projection, and is not asserted to be a chain
map: an incoming mixed differential can cross the new boundary.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ)

/-- The literal factors of the first k negative columns. -/
abbrev Coefficients (k : ℕ) :=
  ∀ i : Fin k, (G.weight (p + (i.val : ℤ))).X (n - 2 * (i.val : ℤ))

/-- The native module of the finite negative-column degree. -/
def term (k : ℕ) : ModuleCat.{u} R := ModuleCat.of R (Coefficients G p n k)

/-- Restrict the actual full product to the prescribed finite prefix. -/
def restrict (k : ℕ) :
    GradedMixedCochainModels.term G p n ⟶ term G p n k := ModuleCat.ofHom
  { toFun x i := x i.val
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

/-- Zero extension of finite terms is only a degreewise section of restriction. -/
def extend (k : ℕ) :
    term G p n k ⟶ GradedMixedCochainModels.term G p n := ModuleCat.ofHom
  { toFun x i := if hi : i < k then x ⟨i, hi⟩ else 0
    map_add' := by intro x y; funext i; by_cases hi : i < k <;> simp [hi]
    map_smul' := by intro r x; funext i; by_cases hi : i < k <;> simp [hi] }

/-- The actual finite product projection has its explicit degreewise right inverse. -/
@[reassoc (attr := simp)]
theorem extend_restrict (k : ℕ) : extend G p n k ≫ restrict G p n k = 𝟙 _ := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  change (fun i : Fin k => if hi : i.val < k then x ⟨i.val, hi⟩ else 0) = x
  funext i
  simp only [dite_eq_left i.isLt]

/-- Every finite negative-column quotient is a split epimorphism on terms. -/
instance restrict_isSplitEpi (k : ℕ) : IsSplitEpi (restrict G p n k) :=
  ⟨⟨{ section_ := extend G p n k, id := extend_restrict G p n k }⟩⟩

/-- Forget the extra columns from a larger finite degree. -/
def cut {k l : ℕ} (h : k ≤ l) : term G p n l ⟶ term G p n k := ModuleCat.ofHom
  { toFun x i := x ⟨i.val, lt_of_lt_of_le i.isLt h⟩
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

/-- The actual full-product projections agree with finite-column forgetting. -/
@[reassoc (attr := simp)]
theorem restrict_cut {k l : ℕ} (h : k ≤ l) :
    restrict G p n l ≫ cut G p n h = restrict G p n k := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  rfl

/-- Finite-column forgetting has identity components at equal widths. -/
@[simp]
theorem cut_refl (k : ℕ) : cut G p n (le_refl k) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  rfl

/-- Finite-column forgetting retains the original composite component maps. -/
@[reassoc]
theorem cut_comp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    cut G p n hlm ≫ cut G p n hkl = cut G p n (hkl.trans hlm) := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  rfl

/-- Zero extension between finite degrees is again only a map of underlying modules. -/
def extendFinite {k l : ℕ} (h : k ≤ l) : term G p n k ⟶ term G p n l := ModuleCat.ofHom
  { toFun x i := if hi : i.val < k then x ⟨i.val, hi⟩ else 0
    map_add' := by intro x y; funext i; by_cases hi : i.val < k <;> simp [hi]
    map_smul' := by intro r x; funext i; by_cases hi : i.val < k <;> simp [hi] }

/-- The finite forgetting map has the stated degreewise zero-extension section. -/
@[reassoc (attr := simp)]
theorem extendFinite_cut {k l : ℕ} (h : k ≤ l) :
    extendFinite G p n h ≫ cut G p n h = 𝟙 _ := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  change (fun i : Fin k => if hi : i.val < k then x ⟨i.val, hi⟩ else 0) = x
  funext i
  simp only [dite_eq_left i.isLt]

/-- Bonding maps are split epimorphisms on terms without any splitting of the mixed differential. -/
instance cut_isSplitEpi {k l : ℕ} (h : k ≤ l) : IsSplitEpi (cut G p n h) :=
  ⟨⟨{ section_ := extendFinite G p n h, id := extendFinite_cut G p n h }⟩⟩

/-- The finite differential is the existing full mixed differential restricted to the prefix. -/
def differential (k : ℕ) : term G p n k ⟶ term G p (n + 1) k :=
  extend G p n k ≫ GradedMixedCochainModels.differential G p n ≫ restrict G p (n + 1) k

/-- Lower triangularity of d+uε makes the actual full restriction commute with differentials. -/
@[reassoc]
theorem differential_restrict (k : ℕ) :
    GradedMixedCochainModels.differential G p n ≫ restrict G p (n + 1) k =
      restrict G p n k ≫ differential G p n k := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  let y : GradedMixedCochainModels.Coefficients G p n :=
    (extend G p n k).hom ((restrict G p n k).hom x)
  change (fun i : Fin k => (GradedMixedCochainModels.differential G p n).hom x i.val) =
    (fun i : Fin k => (GradedMixedCochainModels.differential G p n).hom y i.val)
  funext i
  have hy (j : ℕ) (hj : j < k) : y j = x j := by
    change (if _hj : j < k then x j else 0) = x j
    simp [hj]
  rcases i with ⟨i, hi⟩
  let d := (G.weight (p + (i : ℤ))).d (n - 2 * (i : ℤ)) (n + 1 - 2 * (i : ℤ))
  change d (x i) + incoming G p n i x = d (y i) + incoming G p n i y
  rw [hy i hi]
  cases i with
  | zero =>
    have hzero (z : GradedMixedCochainModels.Coefficients G p n) :
        incoming G p n 0 z = 0 := by
      change (0 : GradedMixedCochainModels.Coefficients G p n →ₗ[R]
        (G.weight (p + (0 : ℤ))).X (n + 1 - 2 * 0)) z = 0
      exact LinearMap.zero_apply z
    exact congrArg (fun z => d (x 0) + z) ((hzero x).trans (hzero y).symm)
  | succ j =>
    have hj : j < k := lt_trans (Nat.lt_succ_self j) hi
    let t := (G.epsilon (p + (j : ℤ))).v
      (n - 2 * (j : ℤ)) (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) (by omega)
    let c : (G.weight ((p + (j : ℤ)) + 1)).X
        (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) ⟶
        (G.weight (p + ((j + 1 : ℕ) : ℤ))).X
        (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) :=
      eqToHom (by congr 2; omega)
    have hIncoming : incoming G p n (j + 1) x = incoming G p n (j + 1) y := by
      change c.hom (t.hom (x j)) = c.hom (t.hom (y j))
      exact congrArg (fun z => c.hom (t.hom z)) (hy j hj).symm
    exact congrArg (fun z => d (x (j + 1)) + z) hIncoming

/-- The finite differentials commute with actual forgetting of higher negative columns. -/
@[reassoc]
theorem differential_cut {k l : ℕ} (h : k ≤ l) :
    differential G p n l ≫ cut G p (n + 1) h =
      cut G p n h ≫ differential G p n k := by
  apply (cancel_epi (restrict G p n l)).1
  rw [← Category.assoc, ← differential_restrict, Category.assoc, restrict_cut,
    ← Category.assoc, restrict_cut, ← differential_restrict]

/-- Equality of maps to the full product is detected by all actual finite projections. -/
theorem restrict_hom_ext {A : ModuleCat.{u} R}
    {f g : A ⟶ GradedMixedCochainModels.term G p n}
    (h : ∀ k : ℕ, f ≫ restrict G p n k = g ≫ restrict G p n k) : f = g := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  change (fun i : ℕ => f.hom x i) = (fun i : ℕ => g.hom x i)
  funext i
  have hi := ConcreteCategory.congr_hom (h (i + 1)) x
  exact congrArg (fun z : Coefficients G p n (i + 1) => z ⟨i, Nat.lt_succ_self i⟩) hi

variable {G p} (M : NegativeCyclicModel G p)

include M in
/-- The full-model square and quotient projection give the finite square-zero identity. -/
theorem differential_square (k : ℕ) (n : ℤ) :
    differential G p n k ≫ differential G p (n + 1) k = 0 := by
  apply (cancel_epi (restrict G p n k)).1
  rw [← Category.assoc, ← differential_restrict, Category.assoc,
    ← differential_restrict, ← Category.assoc,
    GradedMixedCochainModels.differential_comp_differential, zero_comp, comp_zero]

/-- The actual width-k negative cochain complex, with no supplied homology outcome. -/
def complex (k : ℕ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => term G p n k) (fun n => differential G p n k)
    (fun n => differential_square M k n)

/-- The actual full negative complex maps to its finite-column quotient complex. -/
def projection (k : ℕ) : M.complex ⟶ complex M k :=
  CochainComplex.ofHom (fun n => (M.termIso n).hom ≫ restrict G p n k) (fun n => by
    simp only [complex, CochainComplex.of_d, Category.assoc]
    rw [← differential_restrict, ← Category.assoc, ← M.differential_eq, Category.assoc])

/-- The projection has precisely the original term normalization followed by finite restriction. -/
@[simp]
theorem projection_f (k : ℕ) (n : ℤ) :
    (projection M k).f n = (M.termIso n).hom ≫ restrict G p n k := rfl

/-- The actual finite-column cochain projection is an epimorphism in every degree. -/
instance projection_f_epi (k : ℕ) (n : ℤ) : Epi ((projection M k).f n) := by
  change Epi ((M.termIso n).hom ≫ restrict G p n k)
  infer_instance

/-- The actual finite-column cochain projection is an epimorphism of complexes. -/
instance projection_epi (k : ℕ) : Epi (projection M k) :=
  HomologicalComplex.epi_of_epi_f _ (fun _ => inferInstance)

/-- Forgetting higher columns is an actual cochain bonding map. -/
def bonding {k l : ℕ} (h : k ≤ l) : complex M l ⟶ complex M k :=
  CochainComplex.ofHom (fun n => cut G p n h) (fun n => by
    simp only [complex, CochainComplex.of_d]
    exact (differential_cut G p n h).symm)

/-- The bonding map has the original finite forgetting components. -/
@[simp]
theorem bonding_f {k l : ℕ} (h : k ≤ l) (n : ℤ) : (bonding M h).f n = cut G p n h := rfl

/-- Finite-column bonding is an epimorphism of complexes, earned from its degreewise sections. -/
instance bonding_epi {k l : ℕ} (h : k ≤ l) : Epi (bonding M h) :=
  HomologicalComplex.epi_of_epi_f _ (fun n => by
    change Epi (cut G p n h)
    infer_instance)

/-- Original full-model projections agree with the actual bonding maps of complexes. -/
@[reassoc (attr := simp)]
theorem projection_bonding {k l : ℕ} (h : k ≤ l) :
    projection M l ≫ bonding M h = projection M k := by
  apply HomologicalComplex.hom_ext
  intro n
  change ((M.termIso n).hom ≫ restrict G p n l) ≫ cut G p n h =
    (M.termIso n).hom ≫ restrict G p n k
  exact Eq.trans (Category.assoc (M.termIso n).hom (restrict G p n l) (cut G p n h))
    (congrArg (fun t : GradedMixedCochainModels.term G p n ⟶ term G p n k =>
      (M.termIso n).hom ≫ t) (restrict_cut G p n h))

/-- A cochain map into the actual full model is determined by all its finite-column projections. -/
theorem projection_hom_ext {K : CochainComplex (ModuleCat.{u} R) ℤ}
    {f g : K ⟶ M.complex} (h : ∀ k, f ≫ projection M k = g ≫ projection M k) : f = g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (cancel_mono (M.termIso n).hom).1
  apply restrict_hom_ext G p n
  intro k
  have hk := congrArg (fun a : K ⟶ complex M k => a.f n) (h k)
  change f.f n ≫ ((M.termIso n).hom ≫ restrict G p n k) =
    g.f n ≫ ((M.termIso n).hom ≫ restrict G p n k) at hk
  exact Eq.trans (Category.assoc (f.f n) (M.termIso n).hom (restrict G p n k))
    (Eq.trans hk (Category.assoc (g.f n) (M.termIso n).hom (restrict G p n k)).symm)

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns
