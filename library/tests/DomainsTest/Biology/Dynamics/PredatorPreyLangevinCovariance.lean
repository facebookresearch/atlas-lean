/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.PredatorPreyLangevinCovariance

import Mathlib.Tactic.NormNum

/-!
# Tests for the predation cross-covariance

With predation rate $m = 1$, conversion efficiency $e = 1/2$, system size $\Omega = 10$ and the
state $(N, P) = (1, 2)$, the predation intensity is $1$; the predator–prey covariance entries of the
Bernoulli, effective and split closures are $-1/20$, $-1/20$ and $0$; the predator variances of
the Bernoulli and effective closures are $1/20$ and $1/40$; the split drift is $(-1, 1/2)$; and the
Bernoulli jump has $\mathbb E[\nu_1 \nu_2] = -1/2$.
-/

open Matrix Domains.Biology.Dynamics.PredatorPreyLangevinCovariance

namespace DomainsTest.Biology.Dynamics.PredatorPreyLangevinCovariance

example : hollingPredation 1 ![1, 2] = 1 := by
  norm_num [hollingPredation]

example :
    langevinCovariance 10 bernoulliStoich (bernoulliRates 1 (1 / 2)) ![1, 2] 0 1 = -1 / 20 := by
  rw [langevinCovariance_apply, Fin.sum_univ_two]
  norm_num [bernoulliStoich, bernoulliRates, hollingPredation]

example : langevinCovariance 10 (effectiveStoich (1 / 2)) (effectiveRates 1) ![1, 2] 0 1 =
    -1 / 20 := by
  rw [langevinCovariance_apply, Fin.sum_univ_one]
  norm_num [effectiveStoich, effectiveRates, hollingPredation]

example : langevinCovariance 10 splitStoich (splitRates 1 (1 / 2)) ![1, 2] 0 1 = 0 := by
  rw [langevinCovariance_apply, Fin.sum_univ_two]
  norm_num [splitStoich, splitRates, hollingPredation]

/-- At $m = 1$, $e = 1/2$, $\Omega = 10$ and $(N, P) = (1, 2)$, the predator variances of the
Bernoulli and effective closures are $1/20$ and $1/40$. -/
example : langevinCovariance 10 bernoulliStoich (bernoulliRates 1 (1 / 2)) ![1, 2] 1 1 = 1 / 20 ∧
    langevinCovariance 10 (effectiveStoich (1 / 2)) (effectiveRates 1) ![1, 2] 1 1 = 1 / 40 := by
  constructor
  · rw [langevinCovariance_apply, Fin.sum_univ_two]
    norm_num [bernoulliStoich, bernoulliRates, hollingPredation]
  · rw [langevinCovariance_apply, Fin.sum_univ_one]
    norm_num [effectiveStoich, effectiveRates, hollingPredation]

example : langevinDrift splitStoich (splitRates 1 (1 / 2)) ![1, 2] = ![-1, 1 / 2] := by
  funext i
  fin_cases i <;>
    norm_num [langevinDrift_apply, Fin.sum_univ_two, splitStoich, splitRates, hollingPredation]

example : ∫ ν, ν 0 * ν 1 ∂(bernoulliJumpLaw (1 / 2)) = -1 / 2 := by
  rw [(langevinCovariance_bernoulli_eq_integral (by norm_num) (by norm_num) 1 10 ![1, 2] 0 1).2]
  norm_num

end DomainsTest.Biology.Dynamics.PredatorPreyLangevinCovariance
