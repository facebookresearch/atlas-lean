/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuadraticTestingTradeoff

open InformationTheory Set MeasureTheory

-- A test that accepts three quarters of the uniform law accepts at least nine sixteenths
-- of the triangular law, no matter how the test randomizes.
example (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (h : 3/4 ≤ ∫ x in (0:ℝ)..1, f x) : 9/16 ≤ ∫ x in (0:ℝ)..1, f x * (2*x) := by
  have b := (quadratic_testing_tradeoff.1 (3/4) ⟨by norm_num,by norm_num⟩).2
    (show (∫ x in (0:ℝ)..1, f x*(2*x)) ∈ _ from ⟨f,⟨hf,hb⟩,h,rfl⟩)
  norm_num at b
  exact b
