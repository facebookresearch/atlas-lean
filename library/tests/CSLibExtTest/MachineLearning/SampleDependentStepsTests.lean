/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SampleDependentSteps
import Mathlib.Tactic.NormNum

/-!
# Tests for steps that depend on the drawn example

All examples are on the real line with $n = 2$ examples, curvatures $h = (1, 9)$ and centres
$c = (0, 1)$, and means are over indices drawn uniformly and independently; the last example fixes
the index. Every hypothesis of the theorems is proved in the examples.

* The minimizer of the mean loss is $c^* = 9/10$; the constant step $1/10$ gives the weighted centre
  $9/10$, and the steps $1/(2h_k)$ give $\bar c = 1/2$, with $f(1/2) - f(9/10) = 2/5$.
* The steps $1/(2h_k)$ from $3$: the mean of $w_N$ is $1/2 + (1/2)^N \cdot 5/2$ for every $N$, the
  mean of $|w_N - 1/2|^2$ tends to $1/12$, and $N$ times the mean of $|\bar w_N - 1/2|^2$ tends
  to $1/4$.
* The point $1/2$ minimizes $\frac12 \sum_k \frac{1}{2h_k} f_k$.
* The constant step $1/10$ from $3$: the mean of $|w_N - 9/10|^2$ tends to $81/5900$.
* The steps $1/h_k$ (the exact line search) from $3$: after one step with the second example the
  iterate is $1$.
-/

namespace Cslib.MachineLearning.SampleDependentSteps

open Finset Filter Topology MeasureTheory
open CSLibExt.MachineLearning.GeneralizationBounds (sgmIterate sgmOutput indexMeasure)

-- The curvatures `(1, 9)`.
private abbrev hs : Fin 2 → ℝ := ![1, 9]

-- The centres `(0, 1)`.
private abbrev cs : Fin 2 → ℝ := ![0, 1]

/-! ### The weighted centres and the excess loss -/

example :
    (2 : ℝ)⁻¹ * ∑ k, hs k / 2 * ‖(2 : ℝ)⁻¹ * ∑ k, cs k - cs k‖ ^ 2 -
        (2 : ℝ)⁻¹ * ∑ k, hs k / 2 * ‖(∑ k, hs k)⁻¹ * ∑ k, hs k * cs k - cs k‖ ^ 2 = 2 / 5 ∧
      (∑ k, hs k)⁻¹ * ∑ k, hs k * cs k = 9 / 10 ∧
      (2 : ℝ)⁻¹ * ∑ k, cs k = 1 / 2 := by
  have h := (steps_inverse_to_curvature (E := ℝ) hs (fun k => by fin_cases k <;> norm_num) cs).2.2.2
  simp only [smul_eq_mul, Nat.cast_ofNat] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [h]
    simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]

example : (∑ k, (1 / 10 : ℝ) * hs k)⁻¹ * ∑ k, ((1 / 10 : ℝ) * hs k) * cs k = 9 / 10 := by
  simp [Fin.sum_univ_two]
  norm_num

example :
    (∑ k, (1 / 2 : ℝ) / hs k * hs k)⁻¹ * ∑ k, ((1 / 2 : ℝ) / hs k * hs k) * cs k = 1 / 2 := by
  have h := (steps_inverse_to_curvature (E := ℝ) hs (fun k => by fin_cases k <;> norm_num) cs).2.2.1
    (1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [h]
  simp [Fin.sum_univ_two]

/-! ### The steps `1/(2h_k)` -/

-- The steps `1/(2h_k)`.
private noncomputable abbrev halfSteps : Fin 2 → ℝ := ![1 / 2, 1 / 18]

example (N : ℕ) :
    ∫ κ, sgmOutput (fun w k => halfSteps k * (hs k / 2 * ‖w - cs k‖ ^ 2)) (fun _ => 1) (3 : ℝ) id
      N κ ∂(indexMeasure 2 N) = 1 / 2 + (1 / 2) ^ N * (5 / 2) := by
  have h := (mean_of_iterates (E := ℝ) hs halfSteps cs 3).1 (by simp [Fin.sum_univ_two]; norm_num) N
  rw [h]
  simp [Fin.sum_univ_two]
  norm_num
  rw [one_div, inv_pow]

example :
    Tendsto (fun N => ∫ κ, ‖sgmOutput (fun w k => halfSteps k * (hs k / 2 * ‖w - cs k‖ ^ 2))
      (fun _ => 1) (3 : ℝ) id N κ - 1 / 2‖ ^ 2 ∂(indexMeasure 2 N)) atTop (𝓝 (1 / 12)) := by
  have h := (second_moment_of_iterates (E := ℝ) hs halfSteps cs 3).2
    (by simp [Fin.sum_univ_two]; norm_num)
  have e : ((∑ k, halfSteps k * hs k)⁻¹ • ∑ k, (halfSteps k * hs k) • cs k : ℝ) = 1 / 2 := by
    simp [Fin.sum_univ_two]
    norm_num
  simp only [e] at h
  convert h using 2
  simp [Fin.sum_univ_two]
  norm_num

example :
    Tendsto (fun N : ℕ => (N : ℝ) * ∫ κ, ‖(N : ℝ)⁻¹ • ∑ t ∈ range N,
      sgmIterate (fun w k => halfSteps k * (hs k / 2 * ‖w - cs k‖ ^ 2)) (fun _ => 1) (3 : ℝ) id
        (fun s => if hs : s < N then κ ⟨s, hs⟩ else 0) (t + 1) - 1 / 2‖ ^ 2 ∂(indexMeasure 2 N))
      atTop (𝓝 (1 / 4)) := by
  have h := ((averaged_iterates (E := ℝ) hs halfSteps cs 3)
    (by simp [Fin.sum_univ_two]; norm_num)).2
  have e : ((∑ k, halfSteps k * hs k)⁻¹ • ∑ k, (halfSteps k * hs k) • cs k : ℝ) = 1 / 2 := by
    simp [Fin.sum_univ_two]
    norm_num
  simp only [e] at h
  convert h using 2
  simp [Fin.sum_univ_two]
  norm_num

-- The point `1/2` minimizes the reweighted mean loss.
example (w : ℝ) :
    (2 : ℝ)⁻¹ * ∑ k, halfSteps k * (hs k / 2 * ‖(1 / 2 : ℝ) - cs k‖ ^ 2) ≤
      (2 : ℝ)⁻¹ * ∑ k, halfSteps k * (hs k / 2 * ‖w - cs k‖ ^ 2) := by
  have h := (steps_inverse_to_curvature (E := ℝ) (fun k => halfSteps k * hs k)
    (fun k => by fin_cases k <;> norm_num) cs).1 w
  have e : ((∑ k, halfSteps k * hs k)⁻¹ • ∑ k, (halfSteps k * hs k) • cs k : ℝ) = 1 / 2 := by
    simp [Fin.sum_univ_two]
    norm_num
  simp only [e, Nat.cast_ofNat] at h
  have e2 : ∀ v : ℝ, ∑ k, halfSteps k * (hs k / 2 * ‖v - cs k‖ ^ 2) =
      ∑ k, halfSteps k * hs k / 2 * ‖v - cs k‖ ^ 2 := fun v => by
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [e2, e2, h]
  have : 0 ≤ (∑ k, halfSteps k * hs k) / 2 / 2 * ‖w - 1 / 2‖ ^ 2 := by
    have : 0 ≤ ∑ k, halfSteps k * hs k := by simp [Fin.sum_univ_two]; norm_num
    positivity
  linarith

/-! ### The constant step `1/10` -/

example :
    Tendsto (fun N => ∫ κ, ‖sgmOutput (fun w k => (1 / 10 : ℝ) * (hs k / 2 * ‖w - cs k‖ ^ 2))
      (fun _ => 1) (3 : ℝ) id N κ - 9 / 10‖ ^ 2 ∂(indexMeasure 2 N)) atTop
      (𝓝 (81 / 5900)) := by
  have h := (second_moment_of_iterates (E := ℝ) hs (fun _ => 1 / 10) cs 3).2
    (by simp [Fin.sum_univ_two]; norm_num)
  have e : ((∑ k, (1 / 10 : ℝ) * hs k)⁻¹ • ∑ k, ((1 / 10 : ℝ) * hs k) • cs k : ℝ) = 9 / 10 := by
    simp [Fin.sum_univ_two]
    norm_num
  simp only [e] at h
  convert h using 2
  simp [Fin.sum_univ_two]
  norm_num

/-! ### The exact line search -/

example :
    sgmOutput (fun w k => 1 / hs k * (hs k / 2 * ‖w - cs k‖ ^ 2)) (fun _ => 1) (3 : ℝ) id 1
      ![1] = 1 := by
  rw [(exact_line_search (E := ℝ) hs (fun k => by fin_cases k <;> norm_num) cs 3).2 0 ![1]]
  rfl

end Cslib.MachineLearning.SampleDependentSteps
