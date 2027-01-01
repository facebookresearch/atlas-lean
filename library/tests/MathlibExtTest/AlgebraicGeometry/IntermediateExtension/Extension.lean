/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntermediateExtension.Extension

/-! # Stalks and skyscrapers for extension by zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.IntermediateExtension

variable {U X : TopCat.{0}} {j : U ⟶ X} (h : Topology.IsOpenEmbedding j)
  (F : RationalSheaf U)

example : IsIso ((adjunction h).unit.app F) := inferInstance

example (p : U) :
    ((extension h).obj F).presheaf.stalk (j p) ≅ F.presheaf.stalk p :=
  (stalkExtension h p).app F

example (x : X) (hx : x ∉ Set.range j) :
    IsZero (((extension h).obj F).presheaf.stalk x) :=
  stalkExtensionZero h F x hx

example (S : ShortComplex (RationalSheaf U)) (hS : S.Exact) :
    (S.map (extension h)).Exact :=
  hS.map _

open scoped Classical in
example [T1Space X] (p : U) :
    (extension h).obj (skyscraperSheaf p (ModuleCat.of ℚ ℚ)) ≅
      skyscraperSheaf (j p) (ModuleCat.of ℚ ℚ) :=
  extensionSkyscraper h p _
