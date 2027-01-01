/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeFFCurvesLabelledAtlas

/-!
# Tests for the residue-linear labels of perfectoid charts
-/

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativePerfectoidBases
open WantedExt.AlgebraicGeometry.RelativeFFCurves

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
  (S : Space p C) (i : S.perfectoid.atlas.index)

-- Every plus element of a labelled chart has a unique p-th root in the plus ring.
example (x : ((labelledAtlas p C S).base i).pair.plus) :
    ∃! y : ((labelledAtlas p C S).base i).pair.plus, y ^ p = x := by
  have h := ((labelledAtlas p C S).base i).perfect
  obtain ⟨y, hy⟩ := h.surjective x
  exact ⟨y, hy, fun z hz => h.injective (hz.trans hy.symm)⟩

-- Pulling a chart point back twice gives the two successive plus-ring maps on scalars.
example {P Q : Affine p} (f : P ⟶ Q) (g : Q ⟶ ((labelledAtlas p C S).base i).pair) :
    S.coefficients P
      ((LabelledAtlas.chart p C (labelledAtlas p C S) i).hom.app (op P) (affinePoint p (f ≫ g))) =
      (plusMap p f).comp ((plusMap p g).comp
        (algebraMap (Residue p E) ((labelledAtlas p C S).base i).pair.plus)) := by
  exact (labelledAtlas p C S).normalized i P (f ≫ g)
