/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The open corner simplex

`openCornerSimplex n` is the set of vectors in `ℝ^n` with positive coordinates of sum less than one.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex

/-- **Open corner simplex.** For a natural number $n$, the set of vectors $x \in \mathbb{R}^n$ with
$x_i > 0$ for every $i$ and $\sum_i x_i < 1$.

Source: introduced here. -/
def openCornerSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

/-- **The coordinates of a point of the open corner simplex lie in $(0, 1)$.** A vector
$x \in \mathbb{R}^n$ lies in the open corner simplex exactly when $0 < x_i < 1$ for every $i$ and
$\sum_i x_i < 1$; the upper bound on the coordinates follows from the other conditions.

Source: derived here. -/
theorem mem_openCornerSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ openCornerSimplex n ↔ (∀ i, x i ∈ Set.Ioo 0 1) ∧ ∑ i, x i < 1 :=
  ⟨fun h => ⟨fun i => ⟨h.1 i, (Finset.single_le_sum (fun j _ => (h.1 j).le)
    (Finset.mem_univ i)).trans_lt h.2⟩, h.2⟩, fun h => ⟨fun i => (h.1 i).1, h.2⟩⟩

end MathlibExt.Analysis.Convex
