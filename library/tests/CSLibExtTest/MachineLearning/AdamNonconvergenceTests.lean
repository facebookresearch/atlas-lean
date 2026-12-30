/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.AdamNonconvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Adam without momentum on the example

Exact values of the gradients and of the loss of two periods for $C = 3$; the first three points
of Adam without momentum with $\beta_2 = 0$, constant step $1/4$ and start $0$ for $C = 3$; the
instance $C = 3$, $\beta_2 = 1/10$, steps $1/\sqrt{t + 1}$ of the theorems, which is the setting
$\beta_2 = 1/(1 + C^2)$ with $v_0 = 0$; the case $C = 2$, where the average regret tends to $0$;
the regret after no round; and the bound for AdaGrad-Norm with $C = 3$.
-/

open Finset Filter Topology Set Cslib.MachineLearning.AdamNonconvergence

namespace CSLibExtTest.MachineLearning.AdamNonconvergence

/-- The gradients of the first four rounds for $C = 3$ are $3, -1, -1, 3$. -/
example : grad 3 0 = 3 ∧ grad 3 1 = -1 ∧ grad 3 2 = -1 ∧ grad 3 3 = 3 := by
  norm_num [grad]

/-- For $C = 3$ the loss of two full periods at $u$ is $2u$, and for $u \in [-1, 1]$ it lies
between its values at $-1$ and at $1$. -/
example (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∑ t ∈ range 6, grad 3 t * u = 2 * u ∧
      ∑ t ∈ range 6, grad 3 t * (-1) ≤ ∑ t ∈ range 6, grad 3 t * u ∧
      ∑ t ∈ range 6, grad 3 t * u ≤ ∑ t ∈ range 6, grad 3 t * 1 := by
  obtain ⟨h1, h2⟩ := loss_of_full_periods 3 u 2
  refine ⟨?_, (h2 (by norm_num) hu).1, (h2 (by norm_num) hu).2⟩
  rw [h1]; norm_num

/-- With $\beta_2 = 0$, constant step $1/4$, start $x_0 = 0$ and $v_0 = 0$, the first three points
for $C = 3$ are $-1/4$, $0$ and $1/4$: one period moves the point up by $1/4$. -/
example : adamIter 3 0 0 0 (fun _ => 1 / 4) 1 = -1 / 4 ∧
    adamIter 3 0 0 0 (fun _ => 1 / 4) 2 = 0 ∧ adamIter 3 0 0 0 (fun _ => 1 / 4) 3 = 1 / 4 := by
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : adamIter 3 0 0 0 (fun _ => 1 / 4) 1 = -1 / 4 := by
    simp only [adamIter, adamState, grad, clip]
    norm_num [h9]
  have h2 : adamIter 3 0 0 0 (fun _ => 1 / 4) 2 = 0 := by
    simp only [adamIter, adamState, grad, clip]
    norm_num [h9]
  have h3 : adamIter 3 0 0 0 (fun _ => 1 / 4) 3 = 1 / 4 := by
    simp only [adamIter, adamState, grad, clip]
    norm_num [h9]
  exact ⟨h1, h2, h3⟩

/-- For $C = 3$, $\beta_2 = 1/10 = 1/(1 + C^2)$, steps $1/\sqrt{t + 1}$ and $x_0 = v_0 = 0$, the
points tend to $1$ and the average regret against $-1$ tends to $2/3$. -/
example : Tendsto (adamIter 3 (1 / 10) 0 0 fun t : ℕ => 1 / √(t + 1)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℕ => regret 3 (adamIter 3 (1 / 10) 0 0 fun t : ℕ => 1 / √(t + 1)) (-1) T / T)
      atTop (𝓝 (2 / 3)) := by
  have h := (adam_with_inverse_sqrt_steps (C := 3) (β₂ := 1 / 10) (α := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 0 0).2 _ (Set.mem_insert _ _)
  refine ⟨h.1, ?_⟩
  convert h.2 using 2
  norm_num

/-- For $C = 2$ and $\beta_2 = 3/8$, which is beyond $1/(1 + C^2) = 1/5$, with steps
$1/\sqrt{t + 1}$ and any start, the points tend to $1$ and the average regret against $-1$
tends to $0$. -/
example (x₀ v₀ : ℝ) : Tendsto (adamIter 2 (3 / 8) x₀ v₀ fun t : ℕ => 1 / √(t + 1)) atTop (𝓝 1) ∧
    Tendsto
      (fun T : ℕ => regret 2 (adamIter 2 (3 / 8) x₀ v₀ fun t : ℕ => 1 / √(t + 1)) (-1) T / T)
      atTop (𝓝 0) := by
  have h := (adam_with_inverse_sqrt_steps (C := 2) (β₂ := 3 / 8) (α := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) x₀ v₀).2 _ (Set.mem_insert _ _)
  refine ⟨h.1, ?_⟩
  convert h.2 using 2
  norm_num

/-- After no round the regret is $0$. -/
example (C u : ℝ) (x : ℕ → ℝ) : regret C x u 0 = 0 := by
  simp [regret]

/-- For $C = 3$, AdaGrad-Norm with step scale $\sqrt 2$ and $\varepsilon = 0$ started at $0$ has
regret at most $6\sqrt 2\sqrt T$ against every point of $[-1, 1]$. -/
example (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (T : ℕ) :
    regret 3
        (Cslib.MachineLearning.AdaGrad.adagradNormIter clip (fun t _ => grad 3 t) (2 / √2) 0 0)
        u T ≤ 6 * √2 * √T := by
  have h := adagrad_norm_regret_le 3 (x₀ := 0) (by norm_num) hu T
  have hm : max |(3 : ℝ)| 1 = 3 := by norm_num
  rw [hm] at h
  linarith

end CSLibExtTest.MachineLearning.AdamNonconvergence
