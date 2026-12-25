/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.TsodyksMarkramPeriodic
import Mathlib.Tactic.NormNum

/-! # Tests of the periodic Tsodyks–Markram recurrence -/

namespace DomainsTest.Biology.Neuroscience.TsodyksMarkramPeriodic

open Filter
open WantedExt.Biology.TsodyksMarkramWanted WantedExt.Biology.TsodyksMarkramPeriodicWanted

-- At U = 1 the second coordinate resets to 1; uniqueness is global, not just on the square.
example (p : ℝ × ℝ)
    (h : Function.IsFixedPt (fun r : ℝ × ℝ =>
      ((1 - Real.exp (-1)) + (1 - r.2) * Real.exp (-1) * r.1, (1 : ℝ))) p) :
    p = (1 - Real.exp (-1), 1) := by
  obtain ⟨_, _, _, _, _, _, unique, _, _⟩ := tsodyks_markram_periodic_steady_state
    1 1 1 1 1 zero_lt_one le_rfl zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  simpa using unique p (by simpa using h)

-- Test an initial condition different from the resting first pair, with both errors nonzero.
example :
    let step : ℝ × ℝ → ℝ × ℝ := fun p =>
      ((1 - Real.exp (-1)) + (1 - p.2) * Real.exp (-1) * p.1,
        1 / 2 + (1 / 2) * Real.exp (-1) * p.2)
    ∀ᶠ k : ℕ in atTop, 0 < (step^[k] (0, 0)).2 * (step^[k] (0, 0)).1 := by
  obtain ⟨_, _, _, hu, hx, _, _, iter, _⟩ := tsodyks_markram_periodic_steady_state
    (1 / 2) 1 1 1 1 (by norm_num) (by norm_num) zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  have hlim := (iter (0, 0) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩).2
  have hpos := mul_pos (mul_pos zero_lt_one (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hu.1))
    hx.1
  simpa only [one_mul, div_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    hlim.eventually (lt_mem_nhds hpos)

-- The two coordinates use different decay factors and the second sample is at t = 3/2.
example (x u : ℝ → ℝ) (xm um : ℕ → ℝ)
    (h : IsRestingSynapticState (1 / 2) 1 2 (fun k => 1 + (k : ℝ) / 2) x u xm um) :
    (xm 1, u (3 / 2)) =
      ((1 - Real.exp (-1 / 2)) + (1 - u 1) * Real.exp (-1 / 2) * xm 0,
        1 / 2 + (1 / 2) * Real.exp (-1 / 4) * u 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, sampled⟩ := tsodyks_markram_periodic_steady_state
    (1 / 2) 1 2 1 2 (by norm_num) (by norm_num) zero_lt_one (by norm_num) zero_lt_one (by norm_num)
  have hnext := (sampled 1 x u xm um zero_lt_one h).1 0
  norm_num at hnext ⊢
  exact hnext

end DomainsTest.Biology.Neuroscience.TsodyksMarkramPeriodic
