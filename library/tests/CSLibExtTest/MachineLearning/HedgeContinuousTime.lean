/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.HedgeContinuousTime
import Mathlib.Tactic

/-! # Tests for exponential weights in continuous time

* With the rate $\log 3$, over $[0, 1]$, a perfect expert and an expert losing $1$ at every time
  give the regret $\log(3/2) / \log 3$.
* Two experts losing $t$ and $1 - t$ at time $t$: with the rate $1$, over every horizon $T \ge 0$,
  the regret against each of them is at most $\log 2$.
* With the rate $1$ and one perfect expert among two, the regret tends to $\log 2$.

The examples assume only, in the second one, that the horizon is nonnegative; every hypothesis of
the theorems is proved. -/

namespace CSLibExtTest.MachineLearning.HedgeContinuousTime

open _root_.Cslib.MachineLearning.HedgeContinuousTime
open Real Filter Topology

-- With the rate `log 3`, over `[0, 1]`, a perfect expert and an expert losing `1` at every time
-- give the regret `log (3/2) / log 3`.
example :
    let ℓ : Fin 2 → ℝ → ℝ := fun j _ => if j = 0 then 0 else 1
    (∫ t in (0 : ℝ)..1, ∑ j, weight (log 3) ℓ t j * ℓ j t) - cumLoss ℓ 0 1 =
      log (3 / 2) / log 3 :=
  (regret_perfect (η := log 3) (by positivity) zero_le_one 1).trans (by
    rw [mul_one, exp_neg, exp_log (by norm_num)]; norm_num)

-- Two experts losing `t` and `1 - t` at time `t`: with the rate `1`, over every horizon `T ≥ 0`,
-- the regret against each of them is at most `log 2`.
example {T : ℝ} (hT : 0 ≤ T) (i : Fin 2) :
    let ℓ : Fin 2 → ℝ → ℝ := fun j t => if j = 0 then t else 1 - t
    (∫ t in (0 : ℝ)..T, ∑ j, weight 1 ℓ t j * ℓ j t) - cumLoss ℓ i T ≤ log 2 := by
  intro ℓ
  have hℓ : ∀ j, ContinuousOn (ℓ j) (Set.Icc 0 T) := by
    intro j
    by_cases hj : j = 0
    · simp only [ℓ, hj, ↓reduceIte]; exact continuousOn_id
    · simp only [ℓ, hj, ↓reduceIte]; exact continuousOn_const.sub continuousOn_id
  have h := regret_le one_pos hT hℓ i
  simpa using h

-- With the rate `1` and one perfect expert among two, the regret tends to `log 2`.
example :
    let ℓ : Fin 2 → ℝ → ℝ := fun j _ => if j = 0 then 0 else 1
    Tendsto (fun T => (∫ t in (0 : ℝ)..T, ∑ j, weight 1 ℓ t j * ℓ j t) - cumLoss ℓ 0 T) atTop
      (𝓝 (log 2)) := by
  intro ℓ
  convert tendsto_regret_perfect (η := 1) one_pos 1 using 2
  norm_num

end CSLibExtTest.MachineLearning.HedgeContinuousTime
