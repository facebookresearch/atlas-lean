/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.StableLineMapObstruction

/-!
# Tests for the vanishing of the obstruction sheaf of families of stable lines

The conclusion is the vanishing of the first right derived functor of the direct image on the tensor
product of the pulled back tangent sheaf with the pullback of the coefficients. The theorem uses
only the standard axioms.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry
open MathlibExt.AlgebraicGeometry.PerverseSheaves MathlibExt.AlgebraicGeometry.StableLineMaps
open WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted

namespace MathlibExtTest.AlgebraicGeometry.StableLineMapObstruction

example (r : ℕ) (hr : 0 < r) (X : ProjectiveBundle Point 0 r (targetGenerators r))
    (T : ComplexScheme) [IsNoetherian T.left] (F : StableLineFamily r X T) (J : T.left.Modules)
    [J.IsQuasicoherent] :
    IsZero (((Scheme.Modules.pushforward F.curve.π).rightDerived 1).obj
      (MathlibExt.AlgebraicGeometry.AlgebraicLineBundleFamilies.moduleTensor F.curve.X
        (mapTangent F) ((Scheme.Modules.pullback F.curve.π).obj J))) :=
  relative_map_obstruction_vanishes r X T hr F J

/-- info: 'WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted.relative_map_obstruction_vanishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms relative_map_obstruction_vanishes

end MathlibExtTest.AlgebraicGeometry.StableLineMapObstruction
