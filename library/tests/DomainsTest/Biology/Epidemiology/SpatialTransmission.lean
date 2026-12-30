/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SpatialTransmission

/-! # Checks on singletons, a pair of units and an integrable radial kernel -/

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.Epidemiology.SpatialTransmission

-- With no other unit the fixed-duration expected count vanishes.
example : (∫ w : Fin 1 → ℝ, ∑ j ∈ Finset.univ.erase (0 : Fin 1),
    {v : Fin 1 → ℝ | v j ≤ 1}.indicator (1 : (Fin 1 → ℝ) → ℝ) w
      ∂Measure.pi (fun _ : Fin 1 => expMeasure 1)) = 0 := by
  have h := (unitLevelReproduction (fun _ : Fin 1 => 0) 0 (fun _ => 1)
    (fun _ _ => zero_le_one) 1 zero_lt_one).2.2.2.1
  simpa only [one_mul, integral_dirac, show Finset.univ.erase (0 : Fin 1) = ∅ by decide,
    Finset.sum_empty] using h

-- With unit rate and unit exponential duration there is one potential recipient.
example : (∫ t, ∫ w : Fin 2 → ℝ,
    {v : Fin 2 → ℝ | v 1 ≤ t}.indicator (1 : (Fin 2 → ℝ) → ℝ) w
      ∂Measure.pi (fun _ : Fin 2 => expMeasure 1) ∂expMeasure 1) = 1 / 2 := by
  have h := (unitLevelReproduction (fun _ : Fin 2 => 0) 0 (fun _ => 1)
    (fun _ _ => zero_le_one) 1 zero_lt_one).2.2.2.2.2.1
  simpa only [one_mul, div_one, one_add_one_eq_two,
    show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton] using h

example : IntegrableOn (fun r : ℝ => 1 / (1 + r ^ (3 : ℝ)) * r) (Ioi 0) := by
  have h := (unitLevelReproduction (fun _ : Fin 1 => 0) 0 (fun _ => 0)
    (fun _ _ => le_rfl) 1 zero_lt_one).2.2.2.2.2.2.2 1 1 3 zero_le_one zero_lt_one (by norm_num)
  simpa only [div_one] using h.2.2
