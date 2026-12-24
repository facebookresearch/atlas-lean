/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.RiemannInvolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Integration Function MeasureTheory Set

-- Recover the exercise with no extra restrictions on the two requested functions.
example : ∃ f g : ℝ → ℝ, RiemannIntegrable f 0 1 ∧ BijOn g (Icc 0 1) (Icc 0 1) ∧
    ¬ RiemannIntegrable (f ∘ g) 0 1 := by
  obtain ⟨hf, g, _, hbij, _, hL, hU⟩ := exists_involution_separating_darboux_integrals
  refine ⟨_, g, hf, hbij, fun h => ?_⟩
  have heq := h.2.2
  rw [hL, hU] at heq
  norm_num at heq

-- Even agreement almost everywhere with the original step is not enough. Unlike Lebesgue
-- integrability, Riemann integrability can change when only rational values change.
example : ∃ f h : ℝ → ℝ, (h =ᵐ[volume] f) ∧ RiemannIntegrable f 0 1 ∧
    lowerDarbouxIntegral h 0 1 ≠ upperDarbouxIntegral h 0 1 := by
  obtain ⟨hf, g, _, _, hfix, hL, hU⟩ := exists_involution_separating_darboux_integrals
  let f := fun x : ℝ => if x < 1 / 2 then (0 : ℝ) else 1
  refine ⟨f, f ∘ g, ?_, hf, ?_⟩
  · filter_upwards [(countable_range ((↑) : ℚ → ℝ)).ae_notMem volume] with x hx
    change (if g x < 1 / 2 then (0 : ℝ) else 1) = _
    rw [hfix x hx]
  · rw [hL, hU]
    norm_num
