/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul
public import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality
public import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-!
# Optimal dual solutions are supergradients of the LP value function

The primal value function and its supergradient inequality at an optimal dual
solution (unproved).
-/

@[expose] public section

namespace WantedExt.Geometry.LinearProgrammingDualSupergradientWanted

open scoped Matrix

/-- The primal LP value function `V(b) = max {c ⬝ᵥ x | x ≥ 0, A *ᵥ x ≤ b}`,
as an extended real: the supremum of the primal objective values over the
primal-feasible `x`, hence `⊥` when no feasible `x` exists. When the primal is
feasible and bounded above, the supremum is attained, so this is the maximum
(see `MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality`). -/
noncomputable def lpValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) : EReal :=
  sSup {v : EReal | ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧
    (∀ j, (A.mulVec x) j ≤ b j) ∧ ((c ⬝ᵥ x : ℝ) : EReal) = v}

/-- **Optimal dual solutions are supergradients of the LP value function.** For
the primal value function `V(b) = max {c ⬝ᵥ x | x ≥ 0, A *ᵥ x ≤ b}`, with
`V(b) = ⊥` when the primal is infeasible, let `V(b)` be finite (equal to `v`)
and let `y` be an optimal dual solution at `b`: dual-feasible (`y ≥ 0`,
`Aᵀ *ᵥ y ≥ c`) with dual objective value `b ⬝ᵥ y = v`, which is minimality over
the dual-feasible points by strong duality. Then for every `b'`,
`V(b') ≤ V(b) + y ⬝ᵥ (b' - b)`: `y` is a supergradient of the concave function
`V` at `b`. It makes no differentiability claim about `V`.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge
University Press, 2004, §5.6.2, inequality (5.57), applied to the minimization
of `-c ⬝ᵥ x` (https://web.stanford.edu/~boyd/cvxbook/). -/
private theorem_wanted lpOptimalDualSupergradient {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (v : ℝ) (hV : lpValue A b c = (v : EReal))
    (y : Fin m → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hAty : ∀ i, c i ≤ (Aᵀ.mulVec y) i) (hopt : b ⬝ᵥ y = v)
    (b' : Fin m → ℝ) :
    lpValue A b' c ≤ lpValue A b c + ((y ⬝ᵥ (b' - b) : ℝ) : EReal)

end WantedExt.Geometry.LinearProgrammingDualSupergradientWanted
