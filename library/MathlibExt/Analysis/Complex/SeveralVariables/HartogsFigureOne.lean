/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.PNat.Defs

/-!
# Hartogs figures with one annular coordinate

We use the sup metric on `Fin k → ℂ`, so that a ball about zero is a product of discs
of the same radius (`Metric.ball_pi`).
-/

@[expose] public section

open Metric Set

namespace MathlibExt.SeveralComplexVariables

variable (k : ℕ+) (a b : Ioo (0 : ℝ) 1)

/-- For a positive integer $k$ and real $0 < a,b < 1$, the **Hartogs figure** $H_k(a,b)$
consists of the points $(z,w)$ in the open unit polydisc in $\mathbb C \times \mathbb C^k$
for which either $|z| > a$ or $|w_j| < b$ for every $j$. Here the open unit polydisc
means that $|z| < 1$ and $|w_j| < 1$ for every $j$.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§2.1, Theorem 2.1.4, p. 49,
definition for $m=1$)][lebl2026scv] (not read; unverified). -/
noncomputable def hartogsFigureOne : Set (ℂ × (Fin k → ℂ)) :=
  ((ball 0 1 \ closedBall 0 a) ×ˢ ball 0 1) ∪ (ball 0 1 ×ˢ ball 0 b)

theorem isOpen_hartogsFigureOne : IsOpen (hartogsFigureOne k a b) :=
  ((isOpen_ball.sdiff isClosed_closedBall).prod isOpen_ball).union (isOpen_ball.prod isOpen_ball)

theorem hartogsFigureOne_subset : hartogsFigureOne k a b ⊆ ball 0 1 ×ˢ ball 0 1 :=
  union_subset (prod_mono_left sdiff_subset) (prod_mono_right (ball_subset_ball b.property.2.le))

end MathlibExt.SeveralComplexVariables
