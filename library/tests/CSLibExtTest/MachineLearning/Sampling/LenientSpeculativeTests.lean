/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sampling.LenientSpeculative

/-!
# Tests for lenient speculative sampling

* For the uniform law $p$ on two tokens, the draft law $q$ with all its mass on the first token and
  $\lambda = 1/2$, every draft is accepted.
* For the same laws, the kept token is at total variation $1/2$ from $p$, the gain in acceptance
  $a_\lambda - a_1 = 1 - 1/2$.
* For the same laws, the draft and the kept token of the lenient step are equal with probability
  $1 = 1/2 + 1/2$, the bound for couplings.
-/

namespace CSLibExtTest.MachineLearning.Sampling.LenientSpeculative

open scoped ENNReal
open Cslib.MachineLearning.Sampling.LenientSpeculative

-- The uniform law on two tokens.
private noncomputable def half : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

-- `2⁻¹ / 2⁻¹ = 1` in the extended nonnegative reals.
private theorem inv_two_div : (2⁻¹ : ℝ≥0∞) / 2⁻¹ = 1 :=
  ENNReal.div_self (by simp) (by simp)

/-- For the uniform law $p$ on two tokens, the draft law $q$ with all its mass on the first token
and $\lambda = 1/2$, every draft is accepted. -/
example : (lenientStep 2⁻¹ half (PMF.pure true)).map Prod.snd true = 1 := by
  rw [lenientStep_accept (by simp) (by simp), tsum_bool]
  simp [half, PMF.ofFintype_apply, PMF.pure_apply, inv_two_div]

/-- For the same laws, the kept token is at total variation $1/2$ from $p$. -/
example : MathlibExt.Probability.MarkovMixing.tvDist
    (fun y => ((lenientStep 2⁻¹ half (PMF.pure true)).map Prod.fst y).toReal)
    (fun y => (half y).toReal) = 1 / 2 := by
  rw [tvDist_lenientStep (by simp) (ENNReal.inv_le_one.2 one_le_two), tsum_bool, tsum_bool]
  simp [half, PMF.ofFintype_apply, PMF.pure_apply, inv_two_div]
  norm_num

/-- For the same laws, the draft and the kept token of the lenient step are equal with probability
$1$, the bound $a_1 + \mathrm{TV}(o_\lambda, p) = 1/2 + 1/2$ for couplings. -/
example : ((lenientPair 2⁻¹ half (PMF.pure true)).toOuterMeasure {z | z.1 = z.2}).toReal = 1 := by
  rw [(lenientPair_spec (by simp) (ENNReal.inv_le_one.2 one_le_two) half (PMF.pure true)).2,
    tvDist_lenientStep (by simp) (ENNReal.inv_le_one.2 one_le_two), add_sub_cancel, tsum_bool]
  simp [half, PMF.ofFintype_apply, PMF.pure_apply, inv_two_div]

end CSLibExtTest.MachineLearning.Sampling.LenientSpeculative
