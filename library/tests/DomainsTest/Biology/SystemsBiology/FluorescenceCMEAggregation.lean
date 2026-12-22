/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.FluorescenceCMEAggregation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Boundary and non-lumpability tests for fluorescence bins -/

open FluorescenceCME Finset

-- Unequal widths separate the source denominator and the cumulative lower edge.
private def widths (i : ℕ) : ℝ := if i = 0 then 2 else 3

example : gridMatrix widths (0 : Matrix Unit Unit ℝ) (fun _ => 6) 3 (0, ()) (1, ()) = 2 ∧
    gridMatrix widths (0 : Matrix Unit Unit ℝ) (fun _ => 6) 3 (1, ()) (0, ()) = 3 := by
  norm_num [gridMatrix, gridRhs, edgeCurrent, widths, sum_range_succ]

-- Two fine initial point masses are indistinguishable in bins of width two, yet one has an
-- immediate production transition into the next bin and the other does not.
private def atCount (k : ℕ) (x : ℕ) (_g : Unit) : ℝ := if x = k then 1 else 0

example : binMass (fun _ => 2) (atCount 0) 0 () = binMass (fun _ => 2) (atCount 1) 0 () ∧
    edgeCurrent 1 (fun _ : Unit => 1) 0 (atCount 0) 2 () ≠
    edgeCurrent 1 (fun _ : Unit => 1) 0 (atCount 1) 2 () := by
  constructor
  · change (∑ x ∈ Ico 0 2, atCount 0 x ()) = ∑ x ∈ Ico 0 2, atCount 1 x ()
    norm_num [atCount, Nat.Ico_zero_eq_range, sum_range_succ]
  · norm_num [edgeCurrent, atCount]

-- A right-constant path can jump at time one; the fixed time domain excludes it even when it
-- moves between two normalized point masses and all rates are zero.
private noncomputable def jumpingLaw (t : ℝ) : ℕ → Unit → ℝ :=
  if t < 1 then atCount 0 else atCount 1

example : ¬ SolvesConservativeGridODE 1 0 0 0 (atCount 0) jumpingLaw := by
  intro h
  have hc := ((h.2.2 1 zero_le_one 0 ()).hasDerivAt (Ici_mem_nhds zero_lt_one)).continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  have hlt : 1 - δ / 2 < 1 := by linarith
  have hdist : dist (1 - δ / 2) (1 : ℝ) < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
  have bad := hd hdist
  norm_num [jumpingLaw, atCount, hlt, Real.dist_eq] at bad

-- Zero weights solve the zero-rate real ODE, but do not form a probability distribution.
example : SolvesConservativeGridODE 1 (0 : Matrix Unit Unit ℝ) 0 0 0 (fun _ => 0) := by
  refine ⟨by simp, rfl, fun t _ i g => ?_⟩
  simpa [gridRhs, edgeCurrent] using (hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ))

example : ¬ IsFluorescenceCME 1 (0 : Matrix Unit Unit ℝ) 0 0 0 (fun _ => 0) := by
  intro h
  have hsum := (h.histogram_probability (t := 0) le_rfl).2.tsum_eq
  simp [histogramMass] at hsum

-- Two phases in the same bin contribute additively to the observed histogram.
example (i : ℕ) : histogramMass (fun _ (g : Bool) => if g then (1/3 : ℝ) else 1/6) i = 1/2 := by
  norm_num [histogramMass, Fintype.sum_bool]

-- Zero column sums allow a negative off-diagonal entry in the algebraic model, not in the
-- Markov model. In this example the first column contains 1 and −1.
private def signedSwitch : Matrix Bool Bool ℝ := fun g h =>
  if h then 0 else if g then -1 else 1

example : (∀ h, ∑ g, signedSwitch g h = 0) ∧
    ¬ ProbabilityTheory.IsRateMatrix signedSwitch.transpose := by
  constructor
  · intro h; cases h <;> norm_num [signedSwitch, Fintype.sum_bool]
  · intro h
    have hbad := h.nonneg_of_ne (i := false) (j := true) (by decide)
    norm_num [signedSwitch, Matrix.transpose_apply] at hbad
