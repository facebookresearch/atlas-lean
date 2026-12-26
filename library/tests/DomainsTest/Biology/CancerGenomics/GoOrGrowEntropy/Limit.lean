/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Limit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Time grid indexing

For two half steps and the test `1 - t`, the derivative integral samples the first and second
new values, and the initial term is subtracted once.
-/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

example (a : ℕ → ℝ) :
    (∫ t in Ioo (0 : ℝ) 1, a (⌊t / (1 / 2)⌋₊ + 1)) = (a 1 + a 2) / 2 := by
  have h := grid_time_identity (h := 1 / 2) (by norm_num) a (f := fun t => 1 - t)
    (by fun_prop) 2 (by norm_num)
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => 1 - t) t = -1 :=
    fun t => ((hasDerivAt_id' t).const_sub 1).deriv
  norm_num [Finset.sum_range_succ, hd, integral_neg] at h
  linarith
