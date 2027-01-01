/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.BernoulliConvexComparison

/-!
# Tests for Bernoulli variables maximizing a convex function of a bounded sum

For $n$ tosses of a fair coin with faces $0$ and $1$, the second moment of the number of heads is
at most the binomial second moment.

Every hypothesis is proved.
-/

namespace MathlibExtTest.Probability.BernoulliConvexComparisonTests

open MeasureTheory Real Finset MathlibExt.Probability
open scoped ENNReal

-- The uniform law on `Bool`.
private noncomputable def fair : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

-- The uniform law on `Bool` is a probability law.
private instance : IsProbabilityMeasure fair :=
  ⟨by
    simp only [fair, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

-- The face of the coin.
private def face (b : Bool) : ℝ := if b then 1 else 0

-- The face lies in `[0, 1]`.
private theorem face_mem (b : Bool) : face b ∈ Set.Icc 0 1 := by
  unfold face
  split_ifs <;> norm_num

/-- For $n$ coins, the second moment of the number of heads is at most the binomial one. -/
example (n : ℕ) :
    ∫ S, (∑ j, face (S j)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ fair) ≤
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (∫ b, face b ∂fair) ^ k *
        (1 - ∫ b, face b ∂fair) ^ (n - k) * (k : ℝ) ^ 2 :=
  integral_convex_sum_le fair (measurable_of_countable _) face_mem n
    ((even_two.convexOn_pow (𝕜 := ℝ)).subset (Set.subset_univ _) (convex_Icc (0 : ℝ) n))
    (continuous_pow 2).continuousOn

end MathlibExtTest.Probability.BernoulliConvexComparisonTests
