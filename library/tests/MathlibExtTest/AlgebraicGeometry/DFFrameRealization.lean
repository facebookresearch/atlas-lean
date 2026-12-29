/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFFrameRealization

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts

universe u v

-- The isomorphism on a lifted test agrees with the native pullback of the chart isomorphism.
example {X Z : Scheme.{u}} {I : Type v} {Y : I → Scheme.{u}} {p : ∀ i, Y i ⟶ X}
    {g : Scheme.FrameCocycle p} (m : g.LineModel) (i : I) (a : Z ⟶ Y i) :
    pullbackSection a (m.chartIso (𝟙 (Y i)) (Category.id_comp (p i))).hom ≫
      (pullbackComp a (p i)).hom.app m.line =
        (m.chartIso a (rfl : a ≫ p i = a ≫ p i)).hom := by
  apply value_injective
  rw [value_comp, value_pullbackSection, m.chartIso_value, m.chartIso_value]
  simpa only [Category.comp_id] using m.chartFrame_comp (𝟙 (Y i)) (Category.id_comp (p i)) a
