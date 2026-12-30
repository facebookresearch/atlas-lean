/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ThompsonEqualArms
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-!
# Tests for Thompson sampling between two equally good arms

* Before the first round, Thompson sampling plays arm $0$ with probability $1/2$.
* For two arms whose every reward is $1$, arm $0$ is played exactly once in $3$ rounds with
  probability $1/4$, and the mean of $(N_0 - N_1)^2$ after $3$ rounds is $5$.
* For two arms whose every reward is $1$ and the policy that plays each arm with probability $1/2$,
  the mean of $(N_0 - N_1)^2$ after $3$ rounds is $3$.
* For two arms whose every reward is $0$, after $4$ rounds the mean number of plays of arm $0$ is
  $2$ and the mean of $(N_0 - N_1)^2$ is $2$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.Bandit.ThompsonEqualArms

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.Bandit.ThompsonEqualArms

-- two arms whose every reward is `c`
private noncomputable def constantPay (c : ℝ) : StochasticBandit 2 :=
  ⟨fun _ => Measure.dirac c, fun _ => inferInstance⟩

private lemma ae_constantPay (c : ℝ) (k : Fin 2) : ∀ᵐ x ∂(constantPay c).law k, x = c :=
  (ae_dirac_iff (measurableSet_singleton c)).2 rfl

/-- Before the first round, Thompson sampling plays arm $0$ with probability $1/2$. -/
example : (thompsonSampling.kernel 0 (default : History 2 0)).real {0} = 1 / 2 := by
  rw [thompsonSampling_real_zero_of_successes _ (fun k => by simp [successCount, pullCount])]
  simp [pullCount]

/-- For two arms whose every reward is $1$, arm $0$ is played exactly once in $3$ rounds with
probability $1/4$. -/
example : (canonicalLaw (constantPay 1) thompsonSampling 3).real {h | pullCount 0 h = 1} =
    1 / 4 := by
  rw [(pullCount_uniform (ae_constantPay 1) 3).1 1 (by norm_num)]
  norm_num

/-- For two arms whose every reward is $1$, the mean of $(N_0 - N_1)^2$ after $3$ rounds is $5$. -/
example : ∫ h, ((pullCount 0 h : ℝ) - pullCount 1 h) ^ 2
    ∂canonicalLaw (constantPay 1) thompsonSampling 3 = 5 := by
  rw [(pullCount_uniform (ae_constantPay 1) 3).2]
  norm_num

-- the law on two arms with mass `1/2` on each
private noncomputable def coin : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

-- the policy that plays each arm with probability `1/2` after every history
private noncomputable def fairCoin : Policy 2 :=
  ⟨fun _ => Kernel.const _ coin.toMeasure, fun _ => inferInstance⟩

private lemma fairCoin_half (t : ℕ) (h : History 2 t) :
    (fairCoin.kernel t h).real {0} = 1 / 2 := by
  simp [fairCoin, coin, measureReal_def]

/-- For two arms whose every reward is $1$ and the policy that plays each arm with probability
$1/2$, the mean of $(N_0 - N_1)^2$ after $3$ rounds is $3$. -/
example : ∫ h, ((pullCount 0 h : ℝ) - pullCount 1 h) ^ 2
    ∂canonicalLaw (constantPay 1) fairCoin 3 = 3 := by
  rw [pullCount_sq_of_fair fairCoin_half 3]
  norm_num

/-- For two arms whose every reward is $0$, after $4$ rounds the mean number of plays of arm $0$ is
$2$ and the mean of $(N_0 - N_1)^2$ is $2$. -/
example : ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (constantPay 0) thompsonSampling 4 = 2 ∧
    ∫ h, ((pullCount 0 h : ℝ) - pullCount 1 h) ^ 2
      ∂canonicalLaw (constantPay 0) thompsonSampling 4 = 2 := by
  obtain ⟨h1, h2⟩ := moments_pullCount (ae_constantPay 0) 4
  refine ⟨?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h2 (by norm_num)]; norm_num

end CSLibExtTest.MachineLearning.Bandit.ThompsonEqualArms
