/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.GridRegularity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for grid norms and normalized products -/

namespace Cslib.Complexity.GridRegularity

/-- One row with entries `(2, 0)` over two middle indices. -/
private def rowA : Unit → Fin 2 → NNReal := fun _ z => if z = 0 then 2 else 0
/-- One row with entries `(3, 0)` over two middle indices. -/
private def rowB : Unit → Fin 2 → NNReal := fun _ z => if z = 0 then 3 else 0

-- The means are `1` and `3/2`.
example : mean rowA = 1 := by simp [mean, rowA, Fin.sum_univ_two]
example : mean rowB = 3 / 2 := by simp [mean, rowB, Fin.sum_univ_two]

-- The product averages over the common middle index (`6/2 = 3`) and is then divided by the
-- two global means: `3 / (1 · 3/2) = 2`.
example : normalizedProduct rowA rowB () () = 2 := by
  simp [normalizedProduct, mean, rowA, rowB, Fin.sum_univ_two]

/-- The two-by-two diagonal indicator. -/
private def diag : Fin 2 → Fin 2 → NNReal := fun x y => if x = y then 1 else 0

-- The `(2,2)` grid average samples with replacement: of the `16` choices of two rows and two
-- columns, only the two in which all four indices agree contribute `1`.
example : gridAverage diag 2 2 = 2 / 16 := by
  rw [gridAverage, ← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp]
  simp_rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_two, diag]
  norm_num

-- The density of the diagonal is `1/2`.
example : density (fun x y : Fin 2 => decide (x = y)) = 1 / 2 := by
  simp [density, mean, Fin.sum_univ_two]
  norm_num

-- The moment norm is the `k`-th root of the `k`-th absolute moment: the constant `-2` has
-- second moment `4` and norm `2`.
example : lpNorm (fun (_ : Unit) (_ : Unit) => (-2 : ℝ)) 2 = 2 := by
  simp only [lpNorm, Finset.univ_unique, Finset.sum_singleton, Fintype.card_unit]
  norm_num

end Cslib.Complexity.GridRegularity
