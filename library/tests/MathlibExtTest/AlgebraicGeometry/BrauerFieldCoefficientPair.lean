/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BrauerFieldCoefficientPair

/-!
# The coefficient pair of a field extension

The supplied embedding unfolds to the algebra map of the algebraic closures, and it feeds field
restriction of Brauer classes.
-/

noncomputable section

open AlgebraicGeometry.BrauerCoefficients AlgebraicGeometry.BrauerInteroperability
open WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

namespace MathlibExtTest.BrauerFieldCoefficientPair

variable (K L : Type) [Field K] [Field L]
  [Algebra K L] [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

example (u : SeparableClosure K) :
    (((source_field_coefficient_pair K L).embedding u : SeparableClosure L) :
      AlgebraicClosure L) =
      algebraMap (AlgebraicClosure K) (AlgebraicClosure L) (u : AlgebraicClosure K) :=
  rfl

example : Br K →+ Br L :=
  restriction L (Field.absoluteGaloisGroup.mapOfAlgebra K L) (source_field_coefficient_pair K L)

end MathlibExtTest.BrauerFieldCoefficientPair
