/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.ModuleMaps

/-!
# Scalar extension carries homotopy retracts to localized retracts

A composite homotopic to the identity is a quasi-isomorphism at each object. Its inverse
in the localization corrects a splitting up to homotopy to a splitting on the nose.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open CochainComplex.HomComplex

namespace MathlibExt.DGPerfectExtension

universe u
variable {k : Type u} [CommRing k] {C D : DGCat k} {f : C ⟶ D} {R : RestrictionModel f}

private def extendMap (L : ExtensionModel f R) {M N : DGDerivedModules k C} (a : M.obj ⟶ N.obj) :
    (L.functor.obj M).obj ⟶ (L.functor.obj N).obj :=
  (DGFunctor.homEquivDGCycles k _ _).symm ⟨L.functor.dgMap 0 (X := M) (Y := N)
    (asCycle a).val, DGFullSubcategory.mem_dgCycles_iff.mp ((mem_dgCycles k).mpr
      (L.functor.dgDifferential_dgMap_eq_zero ((mem_dgCycles k).mp
        (DGFullSubcategory.mem_dgCycles_iff.mpr (asCycle a).property))))⟩

private theorem extendMap_cycle (L : ExtensionModel f R) {M N : DGDerivedModules k C}
    (a : M.obj ⟶ N.obj) : (asCycle (extendMap L a)).val = L.functor.dgMap 0
      (X := M) (Y := N) (asCycle a).val :=
  congrArg Subtype.val ((DGFunctor.homEquivDGCycles k _ _).apply_symm_apply _)

private theorem extend_boundary (L : ExtensionModel f R) {M N : DGDerivedModules k C}
    (i : M.obj ⟶ N.obj) (r : N.obj ⟶ M.obj) (h : DGHom k (-1) M M)
    (hh : dgDifferential k (-1) h = (asCycle (i ≫ r)).val - dgId k M) :
    dgDifferential k (-1) (L.functor.dgMap (-1) h) =
      (asCycle (extendMap L i ≫ extendMap L r)).val - dgId k (L.functor.obj M) := by
  rw [← L.functor.dgMap_dgDifferential, hh, map_sub]
  change L.functor.dgMap 0 (X := M) (Y := M) (asCycle (i ≫ r)).val -
    L.functor.dgMap 0 (dgId k M) = _
  rw [L.functor.dgMap_dgId]
  congr 1
  rw [DGFunctor.homEquivDGCycles_comp, DGFunctor.homEquivDGCycles_comp]
  rw [dgCompZero_def, dgCompZero_def]
  rw [← DGFullSubcategory.dgComp_eq k (X := M) (Y := N) (Z := M) (asCycle i).val
    (asCycle r).val rfl]
  change L.functor.dgMap 0 (dgComp k (X := M) (Y := N) (Z := M)
    (asCycle i).val (asCycle r).val (show (0 : ℤ) + 0 = 0 by rfl)) = _
  rw [L.functor.dgMap_dgComp, extendMap_cycle L i, extendMap_cycle L r]
  exact DGFullSubcategory.dgComp_eq k _ _ _

/-- A module endomorphism differing from its identity by a boundary is a pointwise quasi-
isomorphism. -/
theorem weak_of_boundary {M : RightModule k C} (m : M ⟶ M) (h : DGHom k (-1) M M)
    (hh : dgDifferential k (-1) h = (asCycle m).val - dgId k M) :
    moduleWeakEquivalences (fun x => canonicalEvaluation x) m := by
  intro x
  let V := M.toEnrichedFunctor.obj x
  let g : V ⟶ V := moduleComponent m x
  have eq : DGFunctor.dgApp k 0 x (asCycle m).val = Cochain.ofHom g := by
    rw [asCycle_app]
    apply Cochain.ext₀
    intro j
    rfl
  let t := DGFunctor.dgApp k (-1) x h
  have ht : δ (-1) 0 t = Cochain.ofHom g - Cochain.ofHom (𝟙 V) := by
    calc
      _ = DGFunctor.dgApp k 0 x (dgDifferential k (-1) h) :=
        ((DGFunctor.dgApp_dgDifferential k h x).trans (dgDifferential_linearHomComplex k _ _)).symm
      _ = _ := by rw [hh, map_sub, eq, DGFunctor.dgApp_dgId, dgId_linearHomComplex]
  let H := (Cochain.equivHomotopy g (𝟙 V)).symm ⟨t, by rw [ht, sub_add_cancel]⟩
  change QuasiIso g
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, H.homologyMap_eq n, HomologicalComplex.homologyMap_id]
  infer_instance

/-- A homotopy retract of a cofibrant module with perfect extension also has perfect extension. -/
theorem perfect_of_extend_homotopyRetract (L : ExtensionModel f R) {M N : DGDerivedModules k C}
    (i : M.obj ⟶ N.obj) (r : N.obj ⟶ M.obj) (h : DGHom k (-1) M M)
    (hh : dgDifferential k (-1) h = (asCycle (i ≫ r)).val - dgId k M)
    (hN : IsPerfectModule D (L.functor.obj N).obj) : IsPerfectModule D (L.functor.obj M).obj := by
  obtain ⟨P, j, s, hjs⟩ := hN
  let a := extendMap L i
  let b := extendMap L r
  have hb : dgDifferential k (-1) (X := (L.functor.obj M).obj) (Y := (L.functor.obj M).obj)
      (L.functor.dgMap (-1) h) = (asCycle (a ≫ b)).val - dgId k (L.functor.obj M).obj := by
    simpa only [DGFullSubcategory.dgDifferential_eq, DGFullSubcategory.dgId_eq] using
      extend_boundary L i r h hh
  let e := Localization.Construction.wIso (a ≫ b) (weak_of_boundary _ _ hb)
  refine ⟨P, (loc D).map a ≫ j, s ≫ (loc D).map b ≫ e.inv, ?_⟩
  rw [Category.assoc, ← Category.assoc j, hjs, Category.id_comp, ← Category.assoc,
    ← Functor.map_comp]
  exact e.hom_inv_id

end MathlibExt.DGPerfectExtension
