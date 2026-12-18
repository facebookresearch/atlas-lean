/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleScalarExtension

/-! # Tests for scalar extension of finite-rank local systems -/

namespace MathlibExtTest.AlgebraicGeometry.ConstructibleComplexesLocalSystemScalarExtension

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

local notation "Z" => TopCat.of ℝ
local notation "F" =>
  Functor.obj (constantSheaf (Opens.grothendieckTopology Z) (ModuleCat ℚ)) (ModuleCat.of ℚ ℚ)

-- The rational constant sheaf is a finite-rank local system before extension.
example : IsFiniteRankLocalSystem ℚ Z F :=
  isFiniteRankLocalSystem_constantSheaf ℚ Z (ModuleCat.of ℚ ℚ)

-- It suffices that the original sheaf is a finite-rank local system.
example : IsFiniteRankLocalSystem ℝ Z ((scalarExtension ℚ ℝ Z).obj F) :=
  scalarExtension_localSystem ℚ ℝ Z F
    (isFiniteRankLocalSystem_constantSheaf ℚ Z (ModuleCat.of ℚ ℚ))

end MathlibExtTest.AlgebraicGeometry.ConstructibleComplexesLocalSystemScalarExtension
