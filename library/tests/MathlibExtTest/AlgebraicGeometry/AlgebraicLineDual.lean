/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AlgebraicLineDual
import MathlibExt.AlgebraicGeometry.NativeTensorComparisons

/-! # Tests for the algebraic dual line -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries LineBundleTaskContracts NativeTensorComparisons
open WantedExt.AlgebraicGeometry.MetrizedLineOperations

variable {K : Type} [Field K] (X : Over (Spec (.of K)))

-- With no norm on the field, the structure sheaf's multiplication has a unique transpose.
example : ∃! g : structureModule X.left ⟶
    (lineDual K X (structureModule X.left) (isLineBundle_structureModule _)).line,
    tensorMap (𝟙 _) g ≫
      (lineDual K X (structureModule X.left) (isLineBundle_structureModule _)).evaluation =
        (tensorLeftUnit X.left (structureModule X.left)).hom :=
  (Function.bijective_iff_existsUnique _).mp
    ((lineDual K X _ (isLineBundle_structureModule _)).universal _) _

-- An endomorphism preserving evaluation fixes every family of functionals, even one
-- parametrized by a test sheaf which is not a line bundle.
example (L T : X.left.Modules) (hL : IsLineBundle L) :
    let D := lineDual K X L hL
    ∀ (f : T ⟶ D.line) (u : D.line ⟶ D.line),
      tensorMap (𝟙 L) u ≫ D.evaluation = D.evaluation → f ≫ u = f := by
  intro D f u hu
  apply (D.universal T).injective
  change tensorMap (𝟙 L) (f ≫ u) ≫ D.evaluation = tensorMap (𝟙 L) f ≫ D.evaluation
  have comp := tensorMap_comp (𝟙 L) (𝟙 L) f u
  rw [Category.id_comp] at comp
  rw [comp, Category.assoc, hu]
