/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.PoissonTransportBalance

/-! # The incoming immigration term at an empty and an occupied site -/

open ProbabilityTheory

example (w : (Unit → ℕ) → ℝ) : arrivalPredecessor w (fun _ => 0) () = 0 := by
  simp [arrivalPredecessor]

example (w : (Unit → ℕ) → ℝ) : arrivalPredecessor w (fun _ => 1) () = w (fun _ => 0) := by
  simp [arrivalPredecessor]
  congr 1

-- Infinite singleton masses cannot masquerade as zero flux through conversion to real values.
example (Q : MeasureTheory.Measure (Unit → ℕ)) (b d : Unit → ℝ) (T : Unit → Unit → ℝ)
    (h : OpenTransportBalance b d T Q) (x : Unit → ℕ) : Q {x} ≠ ⊤ := by
  let : MeasureTheory.IsFiniteMeasure Q := h.1
  exact MeasureTheory.measure_ne_top _ _
