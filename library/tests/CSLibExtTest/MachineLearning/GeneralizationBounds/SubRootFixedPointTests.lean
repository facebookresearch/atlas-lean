/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.GeneralizationBounds.SubRootFixedPoint

/-!
# Tests for the unique positive fixed point of a sub-root function

The square root $\psi(r) = \sqrt{r}$ is sub-root, with the ratio $\psi(r)/\sqrt{r} = 1$:

* it is continuous on $(0, \infty)$;
* $r^* = 1$ is its unique positive fixed point;
* for $r > 0$, $\sqrt{r} \le r$ if and only if $1 \le r$;
* some sub-root function is not continuous at $0$.

Only the third example has a hypothesis, $r > 0$; the hypotheses of the theorems used are proved.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.SubRootFixedPointTests

open Set CSLibExt.MachineLearning.GeneralizationBounds
open scoped NNReal

-- The square root is sub-root.
private theorem isSubRoot_sqrt : IsSubRoot NNReal.sqrt := by
  refine ⟨NNReal.sqrt.monotone, fun a ha b hb _ ↦ ?_⟩
  rw [mem_Ioi] at ha hb
  simp only [Real.coe_sqrt]
  rw [div_self (Real.sqrt_pos.2 (by exact_mod_cast hb)).ne',
    div_self (Real.sqrt_pos.2 (by exact_mod_cast ha)).ne']

/-- The square root is continuous on $(0, \infty)$. -/
example : ContinuousOn NNReal.sqrt (Ioi 0) := isSubRoot_sqrt.continuousOn

/-- The square root has a unique positive fixed point. -/
example : ∃! r, 0 < r ∧ NNReal.sqrt r = r :=
  isSubRoot_sqrt.existsUnique_fixedPoint ⟨1, one_pos, by simp⟩

/-- For $r > 0$, $\sqrt{r} \le r$ if and only if $1 \le r$. -/
example (r : ℝ≥0) (hr : 0 < r) : NNReal.sqrt r ≤ r ↔ 1 ≤ r :=
  isSubRoot_sqrt.le_iff one_pos (by simp) hr

/-- Some sub-root function is not continuous at $0$. -/
example : ∃ ψ : ℝ≥0 → ℝ≥0, IsSubRoot ψ ∧ (∃ r₀, 0 < r₀ ∧ 0 < ψ r₀) ∧ ¬ ContinuousAt ψ 0 :=
  exists_isSubRoot_not_continuousAt_zero

end CSLibExtTest.MachineLearning.GeneralizationBounds.SubRootFixedPointTests
