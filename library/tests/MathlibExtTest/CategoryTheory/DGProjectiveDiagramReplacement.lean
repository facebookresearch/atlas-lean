/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGProjectiveDiagramReplacement
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Tests for projective diagram replacement

Lift a vector through the augmentation of a two-object diagram and follow it along the edge.
Resolving a replacement a second time gives a split augmentation of whole diagrams.
-/

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

variable (C : DGCat ℚ) (D : Fin 2 ⥤ RightModule ℚ C)

example (x : Cᵒᵖ) (v : ((D.obj 0).toEnrichedFunctor.obj x).X (-1)) :
    let R := dg_module_diagram_projective_replacement ℚ C (Fin 2) D
    let e := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
    ∃ w : ((R.diagram.obj 0).toEnrichedFunctor.obj x).X (-1),
      (moduleComponent (R.augmentation.app 0) x).f (-1) w = v ∧
      (moduleComponent (R.augmentation.app 1) x).f (-1)
        ((moduleComponent (R.diagram.map e) x).f (-1) w) =
          (moduleComponent (D.map e) x).f (-1) v := by
  let R := dg_module_diagram_projective_replacement ℚ C (Fin 2) D
  let e := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
  obtain ⟨w, hw⟩ := (R.trivial 0 x).2 (-1) v
  refine ⟨w, hw, ?_⟩
  have hn := congrArg (fun g => moduleComponent g x) (R.augmentation.naturality e)
  rw [moduleComponent_comp, moduleComponent_comp] at hn
  exact (congrArg (fun g : (R.diagram.obj 0).toEnrichedFunctor.obj x ⟶
    (D.obj 1).toEnrichedFunctor.obj x => g.f (-1) w) hn).trans
    (congrArg ((moduleComponent (D.map e) x).f (-1)) hw)

example :
    let R := dg_module_diagram_projective_replacement ℚ C (Fin 2) D
    let S := dg_module_diagram_projective_replacement ℚ C (Fin 2) R.diagram
    ∃ s : R.diagram ⟶ S.diagram, s ≫ S.augmentation = 𝟙 R.diagram := by
  let R := dg_module_diagram_projective_replacement ℚ C (Fin 2) D
  let S := dg_module_diagram_projective_replacement ℚ C (Fin 2) R.diagram
  exact R.cofibrant _ _ S.augmentation S.trivial (𝟙 R.diagram)
