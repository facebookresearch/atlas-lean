/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.ExpGraphAmbientOpenSet

/-! Tests for `MathlibExt.SeveralComplexVariables.isAnalyticSet_expInvGraph_and_not_of_ssubset`.

* The open set $U = \{(z, w) : z \ne 0\}$ exists, and the graph $X$ of $e^{1/z}$ is an analytic
  subvariety of $U$.
* $X$ is not an analytic subvariety of all of $\mathbb{C}^2$, which strictly contains $U$.
* The point $(1, e)$ lies on $X$, and the point $(0, 1)$ does not, although $e^{1/0} = 1$ with the
  convention $1/0 = 0$. -/

open Set TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.AnalyticCyclePairings
open MathlibExt.SeveralComplexVariables

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.ExpGraphAmbientOpenSet

-- The graph of `e^{1/z}` is an analytic subvariety of `U = {z ≠ 0}`.
example : IsAnalyticSet 2
    (⟨{p | p 0 ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const⟩ : Opens (Coordinates 2))
    {v | (v : Coordinates 2) 1 = Complex.exp (1 / (v : Coordinates 2) 0)} :=
  (isAnalyticSet_expInvGraph_and_not_of_ssubset rfl).1

-- It is not an analytic subvariety of all of `ℂ²`, which strictly contains `U`.
example : ¬ IsAnalyticSet 2 (⊤ : Opens (Coordinates 2)) {v | (v : Coordinates 2) 0 ≠ 0 ∧
    (v : Coordinates 2) 1 = Complex.exp (1 / (v : Coordinates 2) 0)} := by
  refine (isAnalyticSet_expInvGraph_and_not_of_ssubset
    (U := ⟨{p | p 0 ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const⟩) rfl).2 ⊤ ?_
  refine ssubset_of_subset_not_subset (subset_univ _) fun h => ?_
  have h0 : (0 : Coordinates 2) ∈ {p : Coordinates 2 | p 0 ≠ 0} := h (mem_univ _)
  exact h0 rfl

-- The point `(1, e)` lies on the graph.
example : (!₂[1, Complex.exp 1] : Coordinates 2) 0 ≠ 0 ∧
    (!₂[1, Complex.exp 1] : Coordinates 2) 1 =
      Complex.exp (1 / (!₂[1, Complex.exp 1] : Coordinates 2) 0) := by
  simp

-- The point `(0, 1)` does not, although `Complex.exp (1 / 0) = 1`.
example : ¬ ((!₂[0, 1] : Coordinates 2) 0 ≠ 0 ∧
    (!₂[0, 1] : Coordinates 2) 1 = Complex.exp (1 / (!₂[0, 1] : Coordinates 2) 0)) := by
  simp

example : Complex.exp (1 / (0 : ℂ)) = 1 := by simp

end MathlibExtTest.Analysis.Complex.SeveralVariables.ExpGraphAmbientOpenSet
