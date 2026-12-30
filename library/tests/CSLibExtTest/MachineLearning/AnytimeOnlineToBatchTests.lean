/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.AnytimeOnlineToBatch
import Mathlib.Tactic

/-!
# Tests for the anytime online-to-batch conversion

* A constant sequence of points has every weighted average equal to that point.
* With the weights `α_t = 1`, the weighted averages are the uniform averages.
* For `F(x) = x²` on the real line with the subgradients `g_t = 2 x_t` and unit weights, the
  conversion gives `(T + 1)(x_T² - u²) ≤ ∑_{t ≤ T} 2 x_t (w_t - u)` for every comparator `u`.
-/

open Finset Cslib.MachineLearning.AnytimeOnlineToBatch
open scoped RealInnerProductSpace

namespace CSLibExtTest.MachineLearning.AnytimeOnlineToBatch

/-- A constant sequence of points has every weighted average equal to that point. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (α : ℕ → ℝ)
    (hα : ∀ t, 0 < α t) (c : E) (t : ℕ) : anytimeAverage α (fun _ => c) t = c :=
  centerMass_const (sum_pos (fun s _ => hα s) nonempty_range_add_one).ne' c

/-- With unit weights, the weighted average is the uniform average. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : ℕ → E) (t : ℕ) :
    anytimeAverage (fun _ => (1 : ℝ)) w t = ((t : ℝ) + 1)⁻¹ • ∑ s ∈ range (t + 1), w s := by
  simp [anytimeAverage, centerMass]

/-- For `F(x) = x²` on the real line, subgradients `2 x_t` and unit weights,
`(T + 1)(x_T² - u²) ≤ ∑_{t ≤ T} 2 x_t (w_t - u)`. -/
example (w : ℕ → ℝ) (T : ℕ) (u : ℝ) :
    ((T : ℝ) + 1) * (anytimeAverage (fun _ => (1 : ℝ)) w T ^ 2 - u ^ 2) ≤
      ∑ t ∈ range (T + 1), 2 * anytimeAverage (fun _ => (1 : ℝ)) w t * (w t - u) := by
  have h := (anytime_online_to_batch convex_univ (fun x : ℝ => x ^ 2) (fun _ => 1) w
    (fun t => 2 * anytimeAverage (fun _ => (1 : ℝ)) w t) T (fun _ _ => one_pos)
    (fun _ _ => Set.mem_univ _) (fun t _ y _ => by
      simp only [RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (y - anytimeAverage (fun _ => (1 : ℝ)) w t)])).2.1 u (Set.mem_univ _)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, one_mul, RCLike.inner_apply,
    conj_trivial] at h
  push_cast at h
  convert h using 2
  ring

end CSLibExtTest.MachineLearning.AnytimeOnlineToBatch
