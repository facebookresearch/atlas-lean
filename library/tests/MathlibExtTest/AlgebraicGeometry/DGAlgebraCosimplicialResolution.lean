/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGAlgebraCosimplicialResolution
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Tests for cosimplicial DG-algebra resolutions

Over the integers, the augmentation of the tensor-unit algebra induces an isomorphism on
zeroth cohomology. In degree one, a lifting square against a surjective quasi-isomorphism
extends from the full two-endpoint latching object to the interval term.
-/

open CategoryTheory Limits
open MathlibExt.Algebra.Homology MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open scoped Simplicial

private noncomputable abbrev unitResolution :=
  dg_algebra_cosimplicial_resolution ℤ (Mon.trivial (Cochains ℤ))

example : IsIso (HomologicalComplex.homologyMap (unitResolution.augmentation.app ⦋0⦌).hom 0) := by
  have hq : QuasiIso (unitResolution.augmentation.app ⦋0⦌).hom := unitResolution.augmentation_weak _
  infer_instance

example {C D : DGAlgebra ℤ} (p : C ⟶ D) (hp : IsDGAlgebraTrivialFibration ℤ p)
    (a : (unitResolution.latching ⦋1⦌).cocone.pt ⟶ C) (b : unitResolution.diagram.obj ⦋1⦌ ⟶ D)
    (h : a ≫ p = (unitResolution.latching ⦋1⦌).isColimit.desc
      (latchingCocone unitResolution.diagram ⦋1⦌) ≫ b) :
    ∃ l : unitResolution.diagram.obj ⦋1⦌ ⟶ C,
      (∀ s : LatchingIndex ⦋1⦌, unitResolution.diagram.map s.obj.hom ≫ l =
        (unitResolution.latching ⦋1⦌).cocone.ι.app s ≫ a) ∧ l ≫ p = b := by
  obtain ⟨l, hl, hr⟩ := unitResolution.reedy_cofibrant ⦋1⦌ C D p hp a b h
  refine ⟨l, fun s => ?_, hr⟩
  rw [← hl, ← Category.assoc, (unitResolution.latching ⦋1⦌).isColimit.fac]
  rfl

private noncomputable abbrev splitResolution := dg_algebra_cosimplicial_resolution ℤ
  ((Mon.trivial (Cochains ℤ)) ⨯ (Mon.trivial (Cochains ℤ)))

-- For the product algebra, both endpoint inclusions induce isomorphisms in cohomology.
example (i : Fin 2) : QuasiIso (splitResolution.diagram.map (SimplexCategory.δ i)).hom := by
  let d : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ i
  have hq : QuasiIso (splitResolution.augmentation.app ⦋1⦌).hom :=
    splitResolution.augmentation_weak _
  have hn := splitResolution.augmentation.naturality d
  have he : (splitResolution.diagram.map d).hom ≫ (splitResolution.augmentation.app ⦋1⦌).hom =
      (splitResolution.augmentation.app ⦋0⦌).hom :=
    congrArg Mon.Hom.hom (hn.trans (Category.comp_id _))
  apply (quasiIso_iff_comp_right _ (splitResolution.augmentation.app ⦋1⦌).hom).mp
  rw [he]
  exact splitResolution.augmentation_weak ⦋0⦌
