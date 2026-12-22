/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MultipleZeta.BiBracketPartition

/-! # Boundary cases and the first nontrivial difference in the partition relation -/

open MetaMathlibExt MvPowerSeries
open scoped PowerSeries

example : coeff 0 (biBracketGen 0) = 1 := by
  change biBracket [] = 1
  ext n
  simp [biBracket, biBracketPartial]

example : biBracketGen 1 = subst (Sum.elim (fun i => X (Sum.inr i))
    (fun i => X (Sum.inl i))) (biBracketGen 1) := by
  refine (biBracketGen_partition_relation 1).trans ?_
  congr 1
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [Finset.univ_unique]

example : biBracketGen 2 = subst (Sum.elim
    ![X (Sum.inr 0) + X (Sum.inr 1), X (Sum.inr 0)]
    ![X (Sum.inl 1), X (Sum.inl 0) - X (Sum.inl 1)]) (biBracketGen 2) := by
  refine (biBracketGen_partition_relation 2).trans ?_
  congr 1
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [Fin.sum_univ_two, Finset.sum_filter]
