/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ArrivalRateRelativeRisk
import Mathlib.Tactic

open Real Set MeasureTheory InformationTheory

-- At the fourth arrival, the unbiased multiplier has 1/2 relative risk,
-- strictly above the optimum 1/3; unbiasedness is not the right criterion.
example : let f := fun x : ℝ => 2^(1+3:ℕ)/((1+2:ℕ).factorial:ℝ)*x^(1+2:ℕ)*exp (-(2*x))
    let R := fun c : ℝ => ∫ x : ℝ in Ioi 0,f x*(c/(2*x)-1)^2
    let M := fun c : ℝ => ∫ x : ℝ in Ioi 0,f x*(c/x)
    M 3=2 ∧ R 3=1/2 ∧ R 2=1/3 := by
  intro f R M
  have h := arrival_rate_relative_risk 1 2 (by norm_num)
  have a := (h.1 3).mpr (by norm_num); have b := h.2.1 3; have c := h.2.1 2
  change M 3=2 at a; change R 3=_ at b; change R 2=_ at c
  exact ⟨a,by rw [b]; norm_num,by rw [c]; norm_num⟩
