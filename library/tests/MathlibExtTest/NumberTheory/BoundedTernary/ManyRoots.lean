/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.ManyRoots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.NumberTheory.BoundedTernary

example : ManyRoots 2 2 := by
  let p : RootDatum 2 := ⟨1, 0, -2, by decide, by decide, ⟨1, 0, by decide⟩⟩
  have h := Real.sqrt_nonneg 2
  have h' := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨{p}, ?_, ?_, ?_⟩
  · rw [Finset.coe_singleton]
    exact Set.injOn_singleton _ _
  · simp only [Finset.mem_singleton, forall_eq]
    norm_num [RootDatum.InBand, p]
    nlinarith
  · norm_num
