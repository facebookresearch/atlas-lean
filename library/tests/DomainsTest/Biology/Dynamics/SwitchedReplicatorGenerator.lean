/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SwitchedReplicatorGenerator
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Domains.Biology.Dynamics.SwitchedReplicatorMutator Set MeasureTheory

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

-- Constant test, regime indicator, and frequency at the left endpoint.
example : HasDerivWithinAt (fun _ : ℝ => ∫ _ω, (1 : ℝ) ∂switchingMeasure a b) 0 (Ici 0) 0 := by
  have h := switched_process_markov_and_generator 0 0 0 1 a b ⟨le_rfl, zero_lt_one⟩
    ⟨le_rfl, zero_lt_one⟩ le_rfl zero_lt_one le_rfl ha hb
  simpa [derivWithin_const, Function.const_def] using
    (h.2 0 ⟨le_rfl, zero_le_one⟩ 0).2.2 (fun _ => Function.const ℝ 1) (fun _ => contDiffOn_const)

example : HasDerivWithinAt (fun t : ℝ => ∫ ω, ![(0 : ℝ), 1] (regime a b 0 ω t)
    ∂switchingMeasure a b) a (Ici 0) 0 := by
  have h := switched_process_markov_and_generator 0 0 0 1 a b ⟨le_rfl, zero_lt_one⟩
    ⟨le_rfl, zero_lt_one⟩ le_rfl zero_lt_one le_rfl ha hb
  simpa [derivWithin_const, swapRegime] using
    (h.2 0 ⟨le_rfl, zero_le_one⟩ 0).2.2 (fun j => Function.const ℝ (![(0 : ℝ), 1] j))
      (fun _ => contDiffOn_const)

example : HasDerivWithinAt (fun t : ℝ => ∫ ω, switchedPath 0 0 0 1 a b 0 1 ω t
    ∂switchingMeasure a b) 1 (Ici 0) 0 := by
  have h := switched_process_markov_and_generator 0 0 0 1 a b ⟨le_rfl, zero_lt_one⟩
    ⟨le_rfl, zero_lt_one⟩ le_rfl zero_lt_one le_rfl ha hb
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 0 ⟨le_rfl, zero_le_one⟩
  simpa [derivWithin_id _ _ hu, field] using
    (h.2 0 ⟨le_rfl, zero_le_one⟩ 1).2.2 (fun _ => id) (fun _ => contDiffOn_id)
