/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.TraceSum
import Mathlib.Analysis.Fourier.ZMod

/-! # Tests of the estimate for extension sums -/

open MetaMathlibExt.Kloosterman Finset

-- The estimate includes characteristic two and zero inverse coefficient.
example :
    ‖∑ x ∈ univ.erase (0 : ZMod 2), ZMod.stdAddChar (Algebra.trace (ZMod 2) (ZMod 2) x)‖ ≤
      665 * Real.sqrt 2 := by
  have hψ : (ZMod.stdAddChar (N := 2)) ≠ 1 := by
    intro h
    exact one_ne_zero (ZMod.injective_stdAddChar (show ZMod.stdAddChar (1 : ZMod 2) =
      ZMod.stdAddChar 0 by rw [h]; rfl))
  have h := norm_trace_sum ZMod.stdAddChar hψ (a := (1 : ZMod 2)) (b := 0) one_ne_zero
  norm_num [ZMod.card] at h ⊢
  exact h
