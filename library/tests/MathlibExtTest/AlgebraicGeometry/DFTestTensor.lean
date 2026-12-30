/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFTestTensor

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry
open AlgebraicLineBundleFamilies GeometricHiggsFamilies NativeTensorComparisons

universe u

open TestSection ModuleTensorPullbackSections

example {X Y Z : Scheme.{u}} (p : Y ⟶ X) (a : Z ⟶ Y)
    (P : PullbackTensorData p) {L M : X.Modules} (s : TestSection L p) (t : TestSection M p) :
    TestSection.map a (P.comparison L M).hom
      (factor p a rfl (res a rfl (pair s t))) =
        pair (eval a le_rfl s) (eval a le_rfl t) := by
  rw [res_pair, factor_pair, factor_res, factor_res]
