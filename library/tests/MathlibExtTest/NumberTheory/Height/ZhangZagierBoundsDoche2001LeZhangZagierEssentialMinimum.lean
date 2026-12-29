/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Height.ZhangZagierBoundsDoche2001LeZhangZagierEssentialMinimum

open MathlibExt.NumberTheory.Height

-- A concrete threshold above Zagier's 1993 bound.
example : (zhangZagierSublevelSet 0.24823 ∩ {α : AlgebraicClosure ℚ | IsIntegral ℤ α}).Finite :=
  doche2001_le_zhangZagierEssentialMinimum _ (by norm_num)

-- Any family of algebraic integers separated from the endpoint by a positive margin is finite
-- if all its heights satisfy the corresponding upper bound.
example (ε : ℝ) (hε : 0 < ε) (S : Set (AlgebraicClosure ℚ))
    (hS : ∀ α ∈ S, IsIntegral ℤ α ∧ zhangZagierHeight α ≤ 0.24824 - ε) : S.Finite := by
  apply (doche2001_le_zhangZagierEssentialMinimum (0.24824 - ε) (by linarith)).subset
  exact fun α hα => ⟨(hS α hα).2, (hS α hα).1⟩
