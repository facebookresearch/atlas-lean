/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KamanoLandenPolyBernoulliMultiPolyBernoulliStarDuality
import MathlibExt.NumberTheory.KamanoLandenPolyBernoulli
import MathlibExt.NumberTheory.KamanoLandenPolyBernoulliGeneralizedMultiplePolylogSumFormula
import MathlibExt.NumberTheory.KamanoLandenPolyBernoulliCSumFormula

/-!
# Tests for duality of multi-poly-Bernoulli-star numbers

Focused tests for `MetaMathlibExt.multiPolyBernoulliStar_duality` on the non-degenerate index
`k = [2]`, whose Hoffman dual `[1, 1]` differs from it: the dual computation itself and the
`n = 0` and `n = 1` coefficient corollaries, where the sign `(-1)^n` is trivial and nontrivial.
-/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.NumberTheory.KamanoLandenPolyBernoulliMultiPolyBernoulliStarDuality

/-- The composition `[2]` of `2`. -/
def kTwo : Composition 2 := ⟨[2], by intro i hi; simp at hi; omega, by decide⟩

/-- The Hoffman dual of `[2]` is `[1, 1]`. -/
theorem hoffmanDual_two : hoffmanDual kTwo.blocks = [1, 1] := by
  change hoffmanDual [2] = [1, 1]
  decide

/-- Duality at `n = 0` for `k = [2]`: the constant coefficients agree. -/
theorem duality_two_zero (F G : ℝ⟦X⟧)
    (hF : (exp ℝ - 1) * F =
      subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar kTwo.blocks))
    (hG : (1 - rescale (-1 : ℝ) (exp ℝ)) * G =
      subst (1 - rescale (-1 : ℝ) (exp ℝ))
        (multiplePolylogStar (hoffmanDual kTwo.blocks))) :
    coeff 0 F = coeff 0 G := by
  have h := multiPolyBernoulliStar_duality kTwo F G hF hG 0
  simpa using h

/-- Duality at `n = 1` for `k = [2]`: the linear coefficients differ by a sign. -/
theorem duality_two_one (F G : ℝ⟦X⟧)
    (hF : (exp ℝ - 1) * F =
      subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar kTwo.blocks))
    (hG : (1 - rescale (-1 : ℝ) (exp ℝ)) * G =
      subst (1 - rescale (-1 : ℝ) (exp ℝ))
        (multiplePolylogStar (hoffmanDual kTwo.blocks))) :
    coeff 1 F = -coeff 1 G := by
  have h := multiPolyBernoulliStar_duality kTwo F G hF hG 1
  simpa using h

end MathlibExtTest.NumberTheory.KamanoLandenPolyBernoulliMultiPolyBernoulliStarDuality
