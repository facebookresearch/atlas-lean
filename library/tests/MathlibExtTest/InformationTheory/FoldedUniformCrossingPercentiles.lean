/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FoldedUniformCrossingPercentiles
import Mathlib.Tactic

open InformationTheory Set

-- Equality at the quartile ranks fixes both near-endpoint distances, without heights.
example (s t : ℝ) (hs : s∈Ioo (0:ℝ) (3/2)) (ht : t∈Ioo (0:ℝ) 1)
    (obs : ∀ u∈({1/4,3/4} : Set ℝ),max ((3/2)*u) (2*(3/2)*u-s)=max u (2*u-t)) :
    s=7/8 ∧ t=1/8 := by
  have h := (folded_uniform_crossing_percentiles (3/2) (1/4) (3/4) (by norm_num)
    (by norm_num)).2.1 s t
  obtain ⟨_,eq,es⟩ := h.mp ⟨hs,ht,by simpa only [one_mul,mul_one] using obs (1/4) (by simp),
    by simpa only [one_mul,mul_one] using obs (3/4) (by simp)⟩
  constructor <;> linarith only [eq,es]
