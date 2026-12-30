/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FictitiousPlay.EmpiricalLimit

/-!
# Tests for limits of fictitious play

* In a game where one row strictly dominates the other, a limit of the row frequencies puts no
  weight on the dominated row.
* In the game with one action for each player, the constant run has convergent frequencies, so
  the hypotheses of the theorem can hold.
-/

open Finset Filter Topology Convexity MathlibExt.GameTheory.FictitiousPlay
  MathlibExt.GameTheory.LemkeHowsonWanted

namespace MathlibExtTest.GameTheory.FictitiousPlay.EmpiricalLimit

/-- The row `true` pays `1` and the row `false` pays `0`, against the single column. -/
private noncomputable def rowPay (i : Bool) (_ : Unit) : ℝ := if i then 1 else 0

-- A limit of the frequencies puts no weight on the strictly dominated row.
example (B : Bool → Unit → ℝ) (r : Run rowPay B) {x : StdSimplex ℝ Bool} {y : StdSimplex ℝ Unit}
    (hx : ∀ i, Tendsto (fun t : ℕ => (#{s ∈ range t | r.row s = i} : ℝ) / t) atTop
      (𝓝 (x.weights i)))
    (hy : ∀ j, Tendsto (fun t : ℕ => (#{s ∈ range t | r.col s = j} : ℝ) / t) atTop
      (𝓝 (y.weights j))) :
    x.weights false = 0 := by
  by_contra hne
  have h := ((isBimatrixNash_iff _ _ _ _).1 (isBimatrixNash_of_tendsto_frequency r hx hy)).1
    false hne
  simp only [bestResponses₁, mem_filter, mem_univ, true_and] at h
  have h1 := h true
  have hy1 : y.weights () = 1 := by simp
  norm_num [rowPay, hy1] at h1

/-- The run of the game with one action for each player. -/
private noncomputable def unitRun : Run (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) fun _ _ => 0 where
  row _ := ()
  col _ := ()
  priorRow := StdSimplex.single ()
  priorCol := StdSimplex.single ()
  massRow := 1
  massCol := 1
  massRow_pos := one_pos
  massCol_pos := one_pos
  row_best _ _ := le_rfl
  col_best _ _ := le_rfl

-- Its frequencies converge to the point masses, and the theorem applies.
example : IsBimatrixNash (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (fun _ _ => 0)
    (StdSimplex.single ()) (StdSimplex.single ()) := by
  have hfreq : Tendsto (fun t : ℕ => (#{s ∈ range t | () = ()} : ℝ) / t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with t ht
      have : (t : ℝ) ≠ 0 := by positivity
      simp [this])
  refine isBimatrixNash_of_tendsto_frequency unitRun (fun i => ?_) fun j => ?_
  · simpa [unitRun] using hfreq
  · simpa [unitRun] using hfreq

end MathlibExtTest.GameTheory.FictitiousPlay.EmpiricalLimit
