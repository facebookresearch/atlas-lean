/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Sequential.ContextTreeWeighting
import Mathlib.Tactic

/-! # Tests for context-tree weighting

* With no past ($D = 0$), the sequence $1, 1$ has probability $\mathrm{kt}(2, 0) = 3/8$.
* With the past $0$ ($D = 1$), the sequence $1, 1$ has probability
  $\frac12 \cdot \frac38 + \frac12 \cdot \frac12 \cdot \frac12 = 5/16$; the tree with two leaves
  gives the product $\frac12 \cdot \frac12 = \frac14 \le 2^1 \cdot \frac{5}{16}$.
* With the past $0$, the sequences of length $2$ have total probability $1$.

Every hypothesis of the theorems is proved for these examples. -/

namespace MathlibExtTest.Probability.Statistics.ContextTreeWeighting

open MathlibExt.Probability.Statistics MathlibExt.Probability.Statistics.ContextTreeWeighting

/-- With no past, the sequence `1, 1` has probability `3/8`. -/
example : ctw (![] : Fin 0 → Bool) ![true, true] = 3 / 8 := by
  have h1 : count (![] : Fin 0 → Bool) ![true, true] [] true = 2 := by decide
  have h0 : count (![] : Fin 0 → Bool) ![true, true] [] false = 0 := by decide
  simp only [ctw, weighted, h1, h0]
  norm_num [ktMass, Finset.prod_range_succ, Nat.factorial]

/-- With the past `0`, the sequence `1, 1` has probability `5/16`. -/
example : ctw ![false] ![true, true] = 5 / 16 := by
  have a1 : count ![false] ![true, true] [] true = 2 := by decide
  have a0 : count ![false] ![true, true] [] false = 0 := by decide
  have b1 : count ![false] ![true, true] [false] true = 1 := by decide
  have b0 : count ![false] ![true, true] [false] false = 0 := by decide
  have c1 : count ![false] ![true, true] [true] true = 1 := by decide
  have c0 : count ![false] ![true, true] [true] false = 0 := by decide
  simp only [ctw, weighted, a1, a0, b1, b0, c1, c0]
  norm_num [ktMass, Finset.prod_range_succ, Nat.factorial]

/-- The tree with two leaves: the product of the masses at the leaves is at most `2 ^ 1` times
the probability. -/
example : ktMass (count ![false] ![true, true] [false] true)
      (count ![false] ![true, true] [false] false) *
    ktMass (count ![false] ![true, true] [true] true)
      (count ![false] ![true, true] [true] false) ≤
    2 ^ 1 * ctw ![false] ![true, true] := by
  have h := prod_leaves_le_ctw ![false] ![true, true] (.node .leaf .leaf) (by decide)
  simpa [Tree.leaves, Tree.cost] using h

/-- With the past `0`, the sequences of length `2` have total probability `1`. -/
example : ∑ x : Fin 2 → Bool, ctw ![false] x = 1 := sum_ctw _ 2

end MathlibExtTest.Probability.Statistics.ContextTreeWeighting
