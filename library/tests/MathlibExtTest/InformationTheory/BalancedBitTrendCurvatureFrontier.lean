/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BalancedBitTrendCurvatureFrontier
import Mathlib.Tactic

open InformationTheory Real MeasureTheory Set

-- At report probability 1/4 and curvature weight 2, a fractional code
-- strictly beats the upper tail's scaled curvature score 1/4.
example : let J := fun f : ℝ → ℝ => ∫ x in (-1:ℝ)..1,f x
    let ok := fun (f : ℝ → ℝ) => J f=1/2 ∧ (∀ x,f x∈Icc (0:ℝ) 1) ∧
      IntervalIntegrable f volume (-1) 1 ∧ IntervalIntegrable (fun x => x*f x) volume (-1) 1
    ∃ f,ok f ∧ 1/4<min |J (fun x => x*f x)| (2*|J (fun x => (x^2-1/3)*f x)|) := by
  intro J ok; by_contra! bad
  have q := (balanced_bit_trend_curvature_frontier (1/2) 2 (by constructor <;> norm_num)
    (by norm_num)).mp (by intro f hf; convert bad f hf using 1; norm_num)
  norm_num at q
