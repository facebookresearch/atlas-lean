/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.StableLineMapTangentBundle

/-! Tests for `MathlibExt.AlgebraicGeometry.StableLineMapTangentBundle`. -/

open AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry
open MathlibExt.AlgebraicGeometry.StableLineMaps
open WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted

namespace StableLineMapTangentBundleTest

variable (T : ComplexScheme) [IsNoetherian T.left]

/-- For maps to the projective line, $\pi_* f^*T_{\mathbb{P}^1}$ has rank three. -/
example (X : ProjectiveBundle Point 0 1 (targetGenerators 1)) (F : StableLineFamily 1 X T) :
    IsBundle (deformationModule F 0 (SheafOfModules.unit T.left.ringCatSheaf)) 3 :=
  relative_map_tangent_bundle 1 X T Nat.one_pos F

/-- For the projective plane it has rank five. -/
example (X : ProjectiveBundle Point 0 2 (targetGenerators 2)) (F : StableLineFamily 2 X T) :
    IsBundle (deformationModule F 0 (SheafOfModules.unit T.left.ringCatSheaf)) 5 :=
  relative_map_tangent_bundle 2 X T two_pos F

end StableLineMapTangentBundleTest
