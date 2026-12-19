/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import MathlibExt.GroupTheory.SumOfElementOrders

import Mathlib.Data.Fintype.EquivFin

/-!
# The square-normalized sum of element orders

For a finite group, divide the sum of its element orders by the square of its cardinality,
in the rationals. The ratio is positive, and it is one for the trivial group.

## References

* Marius Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element
  orders*, §1, p. 3, where the ratio is denoted $\psi''$.
  https://arxiv.org/abs/1904.03340v1
-/

@[expose] public section

namespace Group

variable (G : Type*) [Group G] [Fintype G]

/-- The **square-normalized sum of element orders** of a finite group $G$ is the rational
ratio $\psi(G)/|G|^2$, where $\psi(G)$ is the sum of the orders of all elements of $G$. This is
not the average element order, which divides by $|G|$ rather than its square. -/
noncomputable def squareNormalizedSumOfElementOrders : ℚ :=
  (sumOfElementOrders G : ℚ) / (Fintype.card G : ℚ) ^ 2

/-- The square-normalized sum of element orders of a finite group is positive. -/
theorem square_normalized_sum_of_element_orders_pos : 0 < squareNormalizedSumOfElementOrders G :=
  div_pos (Nat.cast_pos.mpr (sum_of_element_orders_pos G))
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2)

/-- The square-normalized sum of element orders of the trivial group is one. -/
theorem square_normalized_sum_of_element_orders_eq_one_of_subsingleton [Subsingleton G] :
    squareNormalizedSumOfElementOrders G = 1 := by
  have hcard : Fintype.card G = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) Fintype.card_pos
  simp only [squareNormalizedSumOfElementOrders, sum_of_element_orders_eq_one_of_subsingleton,
    hcard, Nat.cast_one, one_pow, div_one]

end Group
