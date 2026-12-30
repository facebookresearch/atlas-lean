/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGScalarExtensionModels
import MathlibExt.CategoryTheory.DGPerfectExtension.ImageAttachments
import MathlibExt.CategoryTheory.DGPerfectExtension.LocalizedRetracts

/-!
# Scalar extension preserves perfect DG modules

For a DG functor `f : C ⟶ D`, any restriction model `R : RestrictionModel f` and any extension
model `L : ExtensionModel f R` satisfy `PreservesPerfect L`: scalar extension sends cofibrant
perfect right `C`-modules to perfect right `D`-modules.

## References

* [B. Keller, *Deriving DG categories* (§6)][keller1994derivingDG] (not read; unverified).
* [B. Toën, *The homotopy theory of dg-categories and derived Morita theory*
  (§3)][toen2004dgMoritaV7] (not read; unverified).
* [B. Toën and M. Vaquié, *Moduli of objects in dg-categories*
  (§2.2)][toenVaquie2005moduliV5] (not read; unverified).
-/

public section

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.DGPerfectExtension

universe u

/-- Scalar extension preserves the native localized finite-cell retractions. -/
theorem dg_scalar_extension_preserves_perfect (k : Type u) [CommRing k]
    (C D : DGCat k) (f : C ⟶ D) (R : RestrictionModel f) (L : ExtensionModel f R) :
  PreservesPerfect L := by
  apply sufficient_cells L
  intro P
  obtain ⟨h, Q, ⟨e⟩⟩ := image L P
  rw [cellModule_eq P]
  refine ⟨cof_of_liftable h, Q, ?_⟩
  rw [cellModule_eq Q]
  let E := (loc D).mapIso (isoOfGr e)
  exact ⟨E.hom, E.inv, E.hom_inv_id⟩
