/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HellingerDistanceKernel

/-!
# Tests for `MathlibExt.Probability.HellingerDistanceKernel`

The Hellinger distance between the laws of two finite kernels is a measurable function of the
point, when the points are countable (two points, for laws on the real line) or the target is
countably generated (the real line, from an uncountable source). It is the constant `0` when the
two kernels agree.
-/

namespace MathlibExtTest.Probability.HellingerDistanceKernel

open MeasureTheory ProbabilityTheory MathlibExt.Probability.HellingerDistance

-- Two points, laws on the real line: the source is countable.
example (κ η : Kernel (Fin 2) ℝ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun a => hellingerDist (κ a) (η a) :=
  measurable_hellingerDist_kernel κ η

-- Laws on the real line from the real line: the target is countably generated.
example (κ η : Kernel ℝ ℝ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun a => hellingerDist (κ a) (η a) :=
  measurable_hellingerDist_kernel κ η

-- When the two kernels agree, the function is the constant `0`.
example (κ : Kernel ℝ ℝ) [IsFiniteKernel κ] :
    (fun a => hellingerDist (κ a) (κ a)) = fun _ => 0 := by
  funext a
  exact hellingerDist_self (κ a)

end MathlibExtTest.Probability.HellingerDistanceKernel
