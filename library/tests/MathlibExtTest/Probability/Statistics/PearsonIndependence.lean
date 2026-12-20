/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.PearsonIndependence
import Mathlib.Tactic.NormNum

open ProbabilityTheory.ContingencyTable

-- Unequal margins: the four expected counts are 3/5, 7/5, 12/5, 28/5.
private def observed (i j : Bool) : ℕ :=
  if i then (if j then 6 else 2) else 1

example : fittedProb observed (false, true) = 7 / 50 := by
  norm_num [fittedProb, observed, total, rowTotal, colTotal, Fintype.sum_bool]

example : pearsonIndependence observed = 10 / 21 := by
  rw [pearsonIndependence_eq_sum]
  norm_num [observed, total, rowTotal, colTotal, Fintype.sum_bool]

-- Independent counts, with different row and column totals.
private def factored (i j : Bool) : ℕ :=
  (if i then 2 else 1) * (if j then 3 else 1)

example : pearsonIndependence factored = 0 := by
  have hr : ∀ i, 0 < rowTotal factored i := by decide
  have hc : ∀ j, 0 < colTotal factored j := by decide
  exact (pearsonIndependence_eq_zero_iff factored hr hc).mpr (by decide)

-- A single row need not have equal counts to give a perfect fit.
example {κ : Type} [Fintype κ] (v : κ → ℕ) (h : ∀ j, 0 < v j) [Nonempty κ] :
    pearsonIndependence (fun (_ : Unit) j => v j) = 0 := by
  apply (pearsonIndependence_eq_zero_iff _ (fun _ => Finset.sum_pos
    (fun j _ => h j) Finset.univ_nonempty) (by simpa [colTotal] using h)).mpr
  simp [total, rowTotal, colTotal, Nat.mul_comm]

-- Structural zeros: an empty row contributes nothing, as does an empty table.
example : pearsonIndependence (fun (i _ : Bool) => if i then 0 else 2) = 0 := by
  rw [pearsonIndependence_eq_sum]
  norm_num [total, rowTotal, colTotal, Fintype.sum_bool]

example : pearsonIndependence (fun (_ _ : Bool) => 0) = 0 := by
  simp [pearsonIndependence_eq_sum, total, rowTotal]
