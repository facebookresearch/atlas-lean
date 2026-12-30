/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CurrentFluctuationBoundUncertaintyRelation
import Mathlib.Algebra.BigOperators.Field

/-!
# Dissipation bound for a generalized current

We contract `currentRate_le` by evaluating the infimum at a multiple of the stationary current.
The equation numbers in `generalizedRate_le` refer to arXiv:1512.02212v3.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted

open Finset
open scoped ENNReal

variable {N : ℕ}

/-- **Dissipation bounds every generalized current** (Gingrich et al. 2016, Eqs. (4)–(5)). In
the setting `Setting r π` (an ergodic chain, its stationary law `π`, and a nonzero stationary
current on every edge of positive rate, as in `currentRate_le`), for every weight `d` with
`j_d^π = ∑_{y<z} d(y, z) j^π(y, z) ≠ 0` and every real `x`,
`I(j_d = x) ≤ (x - j_d^π)² Σ^π / (4 (j_d^π)²)` in `[0, ∞]` (the right side is a nonnegative real
number; in particular every `x` is feasible and `I(j_d = x)` is finite). Eq. (5) is the case
`d = F`.

Source: Gingrich, Horowitz, Perunov and England (2016), Eqs. (4)–(5). -/
theorem generalizedRate_le (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) (h : Setting r π)
    (d : Fin N → Fin N → ℝ) (hd : generalizedCurrent r d (meanCurrent r π) ≠ 0) (x : ℝ) :
    generalizedRate r d x ≤ ENNReal.ofReal ((x - generalizedCurrent r d (meanCurrent r π)) ^ 2 *
      entropyRate r π / (4 * generalizedCurrent r d (meanCurrent r π) ^ 2)) := by
  let m := generalizedCurrent r d (meanCurrent r π)
  let j := fun y z => x / m * meanCurrent r π y z
  have hj : Conservative r j := by
    refine ⟨?_, ?_, ?_⟩
    · intro y z
      dsimp only [j, meanCurrent]
      rw [← mul_neg, neg_sub]
    · intro y z hyz
      have hzy : r z y = 0 := le_antisymm
        (le_of_not_gt fun hz => (h.r_symm_pos z y hz).ne hyz.symm) (h.r_nonneg z y)
      simp [j, meanCurrent, hyz, hzy]
    · intro y
      simp only [j, meanCurrent, ← mul_sum, sum_sub_distrib, h.stationary, sub_self, mul_zero]
  have hx : generalizedCurrent r d j = x := by
    calc
      _ = x / m * generalizedCurrent r d (meanCurrent r π) := by
        unfold generalizedCurrent
        rw [mul_sum]
        exact sum_congr rfl fun e _ => mul_left_comm (d e.1 e.2) (x / m) _
      _ = x := div_mul_cancel₀ x hd
  unfold generalizedRate
  refine iInf_le_of_le j (iInf_le_of_le ⟨hj, hx⟩ ?_)
  refine (currentRate_le r π h j hj).trans_eq (congrArg ENNReal.ofReal ?_)
  rw [entropyRate, mul_sum, sum_div]
  refine sum_congr rfl fun e he => ?_
  have hne := h.current_ne_zero e he
  dsimp only [j, m]
  field_simp

end WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted
