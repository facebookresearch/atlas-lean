/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativePeriodCompletion

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.RelativePeriodCompletion

open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
open MathlibExt.AlgebraicGeometry.AffinoidPeriodRings
open WantedExt.AlgebraicGeometry.UntiltingDivisors

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
  {S : Base p C} (T : Untilting p C S) (L : ScalarLift p C S T)

-- The map on the original rational ring gives back the prescribed geometric theta.
example (b : RamifiedRational p C (residueTest p C S)) :
    thetaPlusToRing p T.affine.pair ((relativePeriodCompletion p C T L).equivalence
      (algebraMap _ (RelativeCompletion p C T L) b)) = relativeTheta p C T L b :=
  congrArg (thetaPlusToRing p T.affine.pair)
    (RingHom.congr_fun (relativePeriodCompletion p C T L).unit b)

-- The comparison detects vanishing at every quotient level, including level zero.
example (n : ℕ) (x : RelativeCompletion p C T L) :
    projection p T.affine.pair n ((relativePeriodCompletion p C T L).equivalence x) = 0 ↔
      AdicCompletion.evalₐ (RingHom.ker (relativeTheta p C T L)) n x = 0 :=
  SetLike.ext_iff.mp ((relativePeriodCompletion p C T L).filtration n) x

end MathlibExtTest.AlgebraicGeometry.RelativePeriodCompletion
