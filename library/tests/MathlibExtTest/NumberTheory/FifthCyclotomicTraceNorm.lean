/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FifthCyclotomicTraceNorm

import Mathlib.Tactic.NormNum

open MetaMathlibExt

example {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {5} ℚ K]
    {ζ : K} (h : IsPrimitiveRoot ζ 5) : Algebra.norm ℚ (1 - ζ) = 5 := by
  have H := (cyclotomic_five_coordinate_trace_norm h 1 (-1) 0 0).2
  norm_num [sub_eq_add_neg] at H ⊢; exact H
