/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Moments

/-!
Two independent standard normal coordinates give a normalized law
with second moment one, third absolute moment at least one, and a
characteristic function given by the square of the scaled factor.
-/

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory BerryEsseenModel
open scoped Real

example : (∫ x, x ^ 2 ∂normalizedLaw (gaussianReal 0 1) 2) = 1 ∧
    1 ≤ thirdMoment (normalizedLaw (gaussianReal 0 1) 2) := by
  have h := standardized_sum standardGaussian_isStandardized 2
  exact ⟨second_moment h, third_moment_ge_one h⟩

example (t : ℝ) : charFun (normalizedLaw (gaussianReal 0 1) 2) t =
    charFun (gaussianReal 0 1) (t / √2) ^ 2 := by
  simpa using char_sum standardGaussian_isStandardized 2 t

end BerryEsseen.VanBeek
