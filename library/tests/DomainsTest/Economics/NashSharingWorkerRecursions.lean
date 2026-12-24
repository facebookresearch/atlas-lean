/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.NashSharingWorkerRecursions
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the worker recursions under Nash sharing

The general form holds outside the model's parameter ranges. With `η = 2`, `c = 1`, `q = -1`,
`β = 3`, `f = 5`, `b = 7` and `Υ' = 0`, both laws a point mass at `2`, and `R = 0`, `R_v = 1`,
the sharing identities hold for the constant functions `J = 1`, `W = -2`, `W^s = 0` and
`W^h = 2`. Then the value of unemployment is `37`, and with `s̃ = 3` and `w = 1` the value of
employment has its closed form.

The model's form applies in its ranges. With `R = 0` the shedding identity, required on
`[0, R)` only, is vacuous: `W^s = 1` differs from `Υ' = 0` everywhere, also below `0`.
-/

namespace DomainsTest.Economics.NashSharingWorkerRecursions

open MeasureTheory Set MetaMathlibExt

/-- Outside the model's ranges (`η = 2`, `q = -1`, `f = 5`), the value of unemployment is `37`. -/
example (Υ : ℝ)
    (hΥ : Υ = 7 + 3 * ((1 - 5) * 0 + 5 * ∫ _x, (2 : ℝ) ∂(Measure.dirac (2 : ℝ)))) :
    Υ = 37 := by
  have h := (worker_recursions_of_sharing_identities 2 3 1 (-1) 5 7 1 0 0 1
    (Measure.dirac 2) (Measure.dirac 2) (by rw [Measure.dirac_apply' _ measurableSet_Iio]; norm_num)
    le_rfl zero_le_one (by rw [Measure.dirac_apply' _ measurableSet_Iic]; norm_num)
    (fun _ => 1) (fun _ => -2) (fun _ => 0) (fun _ => 2) integrableOn_const
    (fun _ _ => by norm_num) (fun _ _ => rfl) (fun _ _ _ => by norm_num)).1 Υ hΥ
  rw [h]
  norm_num

/-- Outside the model's ranges, with `s̃ = 3`, the value of employment has its closed form. -/
example (W₀ : ℝ)
    (hW₀ : W₀ = 1 + 3 * ((∫ _x in Ico 0 0, (3 * 0 + (1 - 3) * (0 : ℝ)) ∂(Measure.dirac (2 : ℝ))) +
      (∫ _x in Icc 0 1, (-2 : ℝ) ∂(Measure.dirac (2 : ℝ))) +
      ∫ _x in Ioi 1, (2 : ℝ) ∂(Measure.dirac (2 : ℝ)))) :
    W₀ = 1 + 3 * 0 + 3 * (2 / (1 - 2)) * (∫ _x in Ioi 1, 1 / (-1) ∂(Measure.dirac (2 : ℝ))) +
      3 * (2 / (1 - 2)) * ∫ _x in Icc 0 1, (1 : ℝ) ∂(Measure.dirac (2 : ℝ)) :=
  (worker_recursions_of_sharing_identities 2 3 1 (-1) 5 7 1 0 0 1
    (Measure.dirac 2) (Measure.dirac 2) (by rw [Measure.dirac_apply' _ measurableSet_Iio]; norm_num)
    le_rfl zero_le_one (by rw [Measure.dirac_apply' _ measurableSet_Iic]; norm_num)
    (fun _ => 1) (fun _ => -2) (fun _ => 0) (fun _ => 2) integrableOn_const
    (fun _ _ => by norm_num) (fun _ _ => rfl) (fun _ _ _ => by norm_num)).2 3 W₀ hW₀

/-- In the model's ranges with `R = 0`, `W^s = 1` and `Υ' = 0`, the value of employment has its
closed form: the shedding identity constrains nothing, also below `0`. -/
example (W₀ : ℝ)
    (hW₀ : W₀ = 1 + 1 / 2 * ((∫ _x in Ico 0 0, (1 / 2 * 0 + (1 - 1 / 2) * (1 : ℝ))
        ∂(Measure.dirac (2 : ℝ))) + (∫ _x in Icc 0 1, (1 : ℝ) ∂(Measure.dirac (2 : ℝ))) +
      ∫ _x in Ioi 1, (2 : ℝ) ∂(Measure.dirac (2 : ℝ)))) :
    W₀ = 1 + 1 / 2 * 0 + 1 / 2 * (1 / 2 / (1 - 1 / 2)) *
        (∫ _x in Ioi 1, 1 / (1 / 2) ∂(Measure.dirac (2 : ℝ))) +
      1 / 2 * (1 / 2 / (1 - 1 / 2)) * ∫ _x in Icc 0 1, (1 : ℝ) ∂(Measure.dirac (2 : ℝ)) :=
  (worker_recursions_of_nash_sharing (1 / 2) (1 / 2) 1 (1 / 2) (1 / 2) 0 1 0 0 1
    (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num)
    (Measure.dirac 2) (Measure.dirac 2) (by rw [Measure.dirac_apply' _ measurableSet_Iio]; norm_num)
    le_rfl zero_le_one (by rw [Measure.dirac_apply' _ measurableSet_Iic]; norm_num)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2) integrableOn_const integrableOn_const
    integrableOn_const integrableOn_const (fun _ _ => by norm_num)
    (fun _ hx => absurd hx.2 (not_lt.mpr hx.1)) (fun _ _ _ => by norm_num)).2 (1 / 2)
    ⟨by norm_num, by norm_num⟩ W₀ hW₀

end DomainsTest.Economics.NashSharingWorkerRecursions
