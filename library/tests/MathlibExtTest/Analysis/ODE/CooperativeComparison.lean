/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.CooperativeComparison
import Mathlib.Analysis.Calculus.Deriv.Basic

open Set

example {b : ℝ} {u d : ℝ → Fin 2 → ℝ} (hc : ∀ i, ContinuousOn (fun s => u s i) (Icc 0 b))
    (hd : ∀ s ∈ Ioc 0 b, ∀ i, HasDerivAt (fun z => u z i) (d s i) s)
    (h0 : 0 ≤ u 0) (h : ∀ s ∈ Ioc 0 b, 0 ≤ d s) : ∀ s ∈ Icc 0 b, 0 ≤ u s := by
  apply CooperativeComparison.nonneg_of_mulVec_le_deriv (C := 0) (fun _ => 0) u d hc hd h0
  · simpa using h
  · simp
  · simp
