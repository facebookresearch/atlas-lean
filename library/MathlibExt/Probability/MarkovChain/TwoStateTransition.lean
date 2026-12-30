/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The transition matrix of a chain on two states

* `twoStateTransition`: the matrix with rows `(1 - α, α)` and `(β, 1 - β)`.
-/

@[expose] public section

namespace MathlibExt.Probability

/-- **Transition matrix of a chain on two states.** For real numbers $\alpha$ and $\beta$, the
matrix with rows $(1 - \alpha, \alpha)$ and $(\beta, 1 - \beta)$, indexed by the states $0$ and $1$.
For $\alpha, \beta \in [0, 1]$ its entry $(i, j)$ is the probability of a move from $i$ to $j$.

Source: introduced here. -/
def twoStateTransition (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - α, α; β, 1 - β]

end MathlibExt.Probability
