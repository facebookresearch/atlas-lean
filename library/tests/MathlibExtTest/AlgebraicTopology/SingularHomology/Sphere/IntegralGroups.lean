/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegralGroups

/-! # All cases of the integral sphere-homology formula -/

open CategoryTheory AlgebraicTopology ZeroObject

noncomputable example : singularHomologyℤ 0 (TopCat.sphere 0) ≅ AddCommGrpCat.of (ℤ × ℤ) :=
  singularHomologySphereIntegralIso 0 0

noncomputable example : singularHomologyℤ 0 (TopCat.sphere 2) ≅ AddCommGrpCat.of ℤ :=
  singularHomologySphereIntegralIso 2 0

noncomputable example : singularHomologyℤ 2 (TopCat.sphere 2) ≅ AddCommGrpCat.of ℤ :=
  singularHomologySphereIntegralIso 2 2

noncomputable example : singularHomologyℤ 1 (TopCat.sphere 2) ≅ 0 :=
  singularHomologySphereIntegralIso 2 1

noncomputable example : singularHomologyℤ 2 (TopCat.sphere 0) ≅ 0 :=
  singularHomologySphereIntegralIso 0 2
