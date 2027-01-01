/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MallowsRanking
import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
import Mathlib.Tactic

/-! # Tests for the Mallows model of rankings

* With three items and $\varphi = 1/2$: the normalizer is $21/8$, item $0$ is above item $1$ and
  item $1$ above item $2$ with probability $2/3$ each, item $0$ is above item $2$ with probability
  $16/21$, and the mean distance is $19/21$.
* No Bradley–Terry rewards give the three probabilities $2/3$, $2/3$ and $16/21$.
* For $0 < \varphi < 1$, the mean rank of item $0$ is less than that of item $2$.

The examples assume only, in the last one, that $0 < \varphi < 1$; the others have no hypothesis. -/

namespace CSLibExtTest.MachineLearning.MallowsRanking

open _root_.Cslib.MachineLearning.MallowsRanking
open _root_.Cslib.MachineLearning
open Finset MetaMathlibExt

-- The six rankings of three items.
private theorem univ_eq : (univ : Finset (Equiv.Perm (Fin 3))) =
    {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 1 2 * Equiv.swap 0 1} := by decide

-- The three rankings of three items with item `0` above item `2`.
private theorem filter_eq : (univ.filter fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 2) =
    {1, Equiv.swap 0 1, Equiv.swap 1 2} := by decide

-- The normalizer for three items and `φ = 1/2`.
private theorem sum_weight_three :
    ∑ σ : Equiv.Perm (Fin 3), (1 / 2 : ℝ) ^ kendallTau σ 1 = 21 / 8 := by
  rw [univ_eq]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have h1 : kendallTau (1 : Equiv.Perm (Fin 3)) 1 = 0 := by decide
  have h2 : kendallTau (Equiv.swap (0 : Fin 3) 1) 1 = 1 := by decide
  have h3 : kendallTau (Equiv.swap (1 : Fin 3) 2) 1 = 1 := by decide
  have h4 : kendallTau (Equiv.swap (0 : Fin 3) 2) 1 = 3 := by decide
  have h5 : kendallTau (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) 1 = 2 := by decide
  have h6 : kendallTau (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) 1 = 2 := by decide
  rw [h1, h2, h3, h4, h5, h6]
  norm_num

-- With `φ = 1/2`, item `0` is above item `1` with probability `2/3`.
example : (∑ σ : Equiv.Perm (Fin 3) with σ 0 < σ 1, (1 / 2 : ℝ) ^ kendallTau σ 1) /
    ∑ σ : Equiv.Perm (Fin 3), (1 / 2 : ℝ) ^ kendallTau σ 1 = 2 / 3 := by
  rw [prob_lt_of_adjacent (by norm_num) (by rfl)]
  norm_num

-- With `φ = 1/2`, item `1` is above item `2` with probability `2/3`.
example : (∑ σ : Equiv.Perm (Fin 3) with σ 1 < σ 2, (1 / 2 : ℝ) ^ kendallTau σ 1) /
    ∑ σ : Equiv.Perm (Fin 3), (1 / 2 : ℝ) ^ kendallTau σ 1 = 2 / 3 := by
  rw [prob_lt_of_adjacent (by norm_num) (by rfl)]
  norm_num

-- With `φ = 1/2`, item `0` is above item `2` with probability `16/21`.
example :
    (∑ σ : Equiv.Perm (Fin 3) with σ 0 < σ 2, (1 / 2 : ℝ) ^ kendallTau σ 1) /
      ∑ σ : Equiv.Perm (Fin 3), (1 / 2 : ℝ) ^ kendallTau σ 1 = 16 / 21 := by
  rw [filter_eq, sum_weight_three, sum_insert (by decide), sum_insert (by decide),
    sum_singleton]
  have h1 : kendallTau (1 : Equiv.Perm (Fin 3)) 1 = 0 := by decide
  have h2 : kendallTau (Equiv.swap (0 : Fin 3) 1) 1 = 1 := by decide
  have h3 : kendallTau (Equiv.swap (1 : Fin 3) 2) 1 = 1 := by decide
  rw [h1, h2, h3]
  norm_num

-- No Bradley–Terry rewards give the three probabilities `2/3`, `2/3` and `16/21`: with the first
-- two, Bradley–Terry gives `4/5` for the third.
example : ¬ ∃ r : Unit × Fin 3 → ℝ, bradleyTerry r () 0 1 = 2 / 3 ∧
    bradleyTerry r () 1 2 = 2 / 3 ∧ bradleyTerry r () 0 2 = 16 / 21 := by
  rintro ⟨r, h01, h12, h02⟩
  simp only [bradleyTerry] at h01 h12 h02
  have e0 := Real.exp_pos (r ((), 0))
  have e1 := Real.exp_pos (r ((), 1))
  have e2 := Real.exp_pos (r ((), 2))
  rw [div_eq_iff (by positivity)] at h01 h12 h02
  nlinarith

-- With `φ = 1/2`, the mean Kendall distance to the centre is `19/21`.
example : (∑ σ : Equiv.Perm (Fin 3), (1 / 2 : ℝ) ^ kendallTau σ 1 * kendallTau σ 1) /
    ∑ σ : Equiv.Perm (Fin 3), (1 / 2 : ℝ) ^ kendallTau σ 1 = 19 / 21 := by
  rw [mean_kendallTau (by norm_num)]
  simp only [sum_range_succ, range_zero, sum_empty]
  norm_num

-- For `0 < φ < 1`, the mean rank of item `0` is less than that of item `2`.
example {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) :
    (∑ σ : Equiv.Perm (Fin 3), φ ^ kendallTau σ 1 * (σ 0 : ℝ)) /
        ∑ σ : Equiv.Perm (Fin 3), φ ^ kendallTau σ 1 <
      (∑ σ : Equiv.Perm (Fin 3), φ ^ kendallTau σ 1 * (σ 2 : ℝ)) /
        ∑ σ : Equiv.Perm (Fin 3), φ ^ kendallTau σ 1 :=
  mean_rank_lt h0 h1 (by decide)

end CSLibExtTest.MachineLearning.MallowsRanking
