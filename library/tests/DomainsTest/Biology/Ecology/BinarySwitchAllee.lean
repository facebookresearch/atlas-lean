/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.BinarySwitchAllee
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the binary switch model of threshold-dependent growth

* A value of the per-capita growth rate at a concrete threshold, rates, death fractions and
  density.
* The source's switching rates, as functions of the number of occupied neighbours, in the
  mean-field rate.
* Logistic growth without a switch, for concrete parameters.
* The three families of parameters for which the per-capita growth rate vanishes identically,
  and one choice for which it has degree six.
* The degree bound, as a usage example.
-/

namespace DomainsTest.Biology.Ecology.BinarySwitchAllee

open Finset Domains.Biology.Ecology.BinarySwitchAllee

-- With threshold `2`, `r = 1`, `R = 2`, `α = 0` and `β = 1/4`, the per-capita growth rate at
-- density `1/2` is `27/64`.
example : perCapitaRate 1 2 0 (1 / 4) 2 (1 / 2) = 27 / 64 := by
  rw [perCapitaRate, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.choose]

-- The source's switching rates (3), as functions of the number of occupied neighbours, turn the
-- mean-field rate (1) into the binary switch model.
example (r R α β C : ℝ) (M : Fin 6) :
    (1 - C) * ∑ n ∈ range 6,
        ((if n ≤ (M : ℕ) then r else R) - 6 * (if n ≤ (M : ℕ) then r * α else R * β) / (6 - n)) *
          (Nat.choose 5 n : ℝ) * C ^ n * (1 - C) ^ (5 - n) -
      (if 6 ≤ (M : ℕ) then r * α else R * β) * C ^ 6 = perCapitaRate r R α β M C :=
  meanField_eq_perCapitaRate r R α β M C _ _ (fun _ _ => rfl) (fun _ _ => rfl)

-- Without a switch, with `r = 2` and `α = 1/2`: logistic growth with growth rate `1` and carrying
-- capacity `1/2`, for every threshold.
example (M : Fin 6) (C : ℝ) :
    C * perCapitaRate 2 2 (1 / 2) (1 / 2) M C = 1 * C * (1 - C / (1 / 2)) := by
  rw [(perCapitaRate_no_switch 2 (1 / 2) M C).2.2.1 (by norm_num)]
  ring

-- With `α = 1` and no switch the model is `dC/dt = -r C²`.
example (r C : ℝ) (M : Fin 6) : C * perCapitaRate r r 1 1 M C = -r * C ^ 2 :=
  (perCapitaRate_no_switch r 1 M C).2.2.2.1 rfl

-- The per-capita growth rate vanishes identically when `r = R = 0` …
example (α β C : ℝ) (M : Fin 6) : perCapitaRate 0 0 α β M C = 0 := by
  simp [perCapitaRate]

-- … when `r = 0`, the threshold is `5` and `β = 0`, for every `R` …
example (R α C : ℝ) : perCapitaRate 0 R α 0 5 C = 0 := by
  simp [perCapitaRate]

-- … and when `R = 0`, the threshold is `0` and `α = 1`, for every `r`.
example (r β C : ℝ) : perCapitaRate r 0 1 β 0 C = 0 := by
  norm_num [perCapitaRate]

-- With `r = 0` and threshold `4`, the per-capita growth rate is `R C⁵ ((1 - 6 β) - (1 - 5 β) C)`.
example (R α β C : ℝ) :
    perCapitaRate 0 R α β 4 C = R * C ^ 5 * ((1 - 6 * β) - (1 - 5 * β) * C) := by
  rw [perCapitaRate, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

-- For `R = 1` and `β = 1` this is `C⁵ (4 C - 5)`, of degree six.
example (α C : ℝ) : perCapitaRate 0 1 α 1 4 C = C ^ 5 * (4 * C - 5) := by
  rw [perCapitaRate, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

-- The per-capita growth rate is a polynomial of degree at most six.
example (r R α β : ℝ) (M : Fin 6) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 6 ∧ ∀ C, perCapitaRate r R α β M C = q.eval C :=
  exists_polynomial_perCapitaRate r R α β M

end DomainsTest.Biology.Ecology.BinarySwitchAllee
