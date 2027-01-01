/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFTestSections

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

-- Pulling around a split pair of maps of tests preserves the section.
example {X Y Z : Scheme.{u}} {L : X.Modules} (p : Y ⟶ X) (f : Z ⟶ Y)
    (g : Y ⟶ Z) (e : g ≫ f = 𝟙 Y) (s : TestSection L p) :
    TestSection.res g (show g ≫ f ≫ p = p by rw [← Category.assoc, e, Category.id_comp])
      (TestSection.res f (rfl : f ≫ p = f ≫ p) s) = s := by
  rw [TestSection.res_res]
  exact (show ∀ (l : Y ⟶ Y), l = 𝟙 Y → ∀ h : l ≫ p = p,
    TestSection.res l h s = s from by
      rintro l rfl h
      exact TestSection.res_id s) (g ≫ f) e _
