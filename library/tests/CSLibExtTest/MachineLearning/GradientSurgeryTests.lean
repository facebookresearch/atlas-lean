/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GradientSurgery
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-!
# Tests for the projection of conflicting gradients

* For $g_1 = (1, 0)$ and $g_2 = (-2, 1)$ in the plane, the plain sum has
  $\langle g_1 + g_2, g_1 \rangle = -1$.
* For the same gradients, the PCGrad direction $d$ has $\langle d, g_1 \rangle = 1/5$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.GradientSurgery

open RealInnerProductSpace Cslib.MachineLearning.GradientSurgery

/-- For $g_1 = (1, 0)$ and $g_2 = (-2, 1)$ in the plane, the plain sum has
$\langle g_1 + g_2, g_1 \rangle = -1$. -/
example : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + !₂[-2, 1], !₂[1, 0]⟫ = -1 := by
  simp only [inner_add_left, PiLp.inner_apply, Fin.sum_univ_two]
  norm_num

/-- For the same gradients, the PCGrad direction $d$ has $\langle d, g_1 \rangle = 1/5$. -/
example : ⟪pcgrad (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-2, 1], !₂[1, 0]⟫ = 1 / 5 := by
  have h : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), !₂[-2, 1]⟫ < 0 := by
    norm_num [PiLp.inner_apply, Fin.sum_univ_two]
  rw [(inner_pcgrad_of_neg h).1, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_two]
  norm_num

end CSLibExtTest.MachineLearning.GradientSurgery
