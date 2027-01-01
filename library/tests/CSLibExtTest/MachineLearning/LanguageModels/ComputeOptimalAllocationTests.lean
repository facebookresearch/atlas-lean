/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.ComputeOptimalAllocation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Tests for the compute-optimal split of parameters and tokens

Exact values for the loss $1/\sqrt N + 1/\sqrt D$, with $E = 0$, $A = B = 1$ and
$\alpha = \beta = 1/2$, and the compute budget $C = 96$:

* the least loss over the real $N, D > 0$ with $6ND = 96$ is $1$, reached exactly for $N = 4$;
* the split with $N = 16$ and $D = 1$, which is $k = 4$, has the loss $5/4$, which is the least loss
  for the budget $96 \cdot 256/625$.

The first example assumes real $N, D > 0$ with $6ND = 96$; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.ComputeOptimalAllocation

open Cslib.MachineLearning.ComputeOptimalAllocation

-- The number of parameters of the best split for the budget `96`.
private theorem best_eq : ((1 : ℝ) / 2 * 1 / (1 / 2 * 1)) ^ (1 / ((1 : ℝ) / 2 + 1 / 2)) *
    ((96 : ℝ) / 6) ^ ((1 : ℝ) / 2 / (1 / 2 + 1 / 2)) = 4 := by
  norm_num

/-- For the loss $1/\sqrt N + 1/\sqrt D$ and real $N, D > 0$ with $6ND = 96$, the loss is at least
$1$, with equality exactly for $N = 4$. -/
example (N D : ℝ) (hN : 0 < N) (hD : 0 < D) (h : 6 * N * D = 96) :
    1 ≤ N ^ (-((1 : ℝ) / 2)) + D ^ (-((1 : ℝ) / 2)) ∧
      (N ^ (-((1 : ℝ) / 2)) + D ^ (-((1 : ℝ) / 2)) = 1 ↔ N = 4) := by
  obtain ⟨-, -, -, hbest⟩ := best_split (E := 0) (A := 1) (B := 1) (α := 1 / 2) (β := 1 / 2)
    (C := 96) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
  have h4 : (4 : ℝ) ^ (-((1 : ℝ) / 2)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), one_div]
  have := hbest N D hN hD h
  simp only [best_eq, zero_add, one_mul] at this
  norm_num [h4] at this ⊢
  exact this

/-- For the loss $1/\sqrt N + 1/\sqrt D$ and the budget $96$, the split with $N = 16$ and $D = 1$
has the loss $5/4$, which the formula of the least loss gives for the budget $96 \cdot 256/625$. -/
example :
    (16 : ℝ) ^ (-((1 : ℝ) / 2)) + (1 : ℝ) ^ (-((1 : ℝ) / 2)) = 5 / 4 ∧
      (0 : ℝ) + ((1 : ℝ) / 2 + 1 / 2) * (1 / (1 / 2)) ^ ((1 : ℝ) / 2 / (1 / 2 + 1 / 2)) *
        (1 / (1 / 2)) ^ ((1 : ℝ) / 2 / (1 / 2 + 1 / 2)) *
          (96 * (256 / 625) / 6) ^ (-((1 : ℝ) / 2 * (1 / 2) / (1 / 2 + 1 / 2))) = 5 / 4 := by
  have h16 : (16 : ℝ) ^ (-((1 : ℝ) / 2)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), one_div]
  have h4 : (4 : ℝ) ^ (-((1 : ℝ) / 2)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), one_div]
  have h4' : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : (16 : ℝ) ^ (-((1 : ℝ) / 2)) + (1 : ℝ) ^ (-((1 : ℝ) / 2)) = 5 / 4 := by
    rw [h16, Real.one_rpow]
    norm_num
  refine ⟨h1, ?_⟩
  obtain ⟨-, -, -, hmin⟩ := misallocation (E := 0) (A := 1) (B := 1) (α := 1 / 2) (β := 1 / 2)
    (C := 96) one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (k := 4) (by norm_num)
  have hφ : ((1 : ℝ) / 2 * 4 ^ (-((1 : ℝ) / 2)) + 1 / 2 * 4 ^ ((1 : ℝ) / 2)) / (1 / 2 + 1 / 2) =
      5 / 4 := by
    rw [h4, h4']
    norm_num
  have hpow : ((5 : ℝ) / 4) ^ (-(((1 : ℝ) / 2 + 1 / 2) / (1 / 2 * (1 / 2)))) = 256 / 625 := by
    rw [show -(((1 : ℝ) / 2 + 1 / 2) / (1 / 2 * (1 / 2))) = ((-4 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    norm_num
  simp only [hφ, hpow, best_eq] at hmin
  rw [hmin]
  norm_num at h1 ⊢

end CSLibExtTest.MachineLearning.ComputeOptimalAllocation
