/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ZeroTruncatedBitMarginals
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ¬∃ p : Fin 2 → ℝ, (∀ i,p i∈Set.Ioo (0:ℝ) 1) ∧
    ∀ i,p i/(1-∏ j,(1-p j))=1/2 := by
  intro ex
  have h := (zero_truncated_bit_marginals 0 (fun _ => 1/2) (by intro; norm_num)).1.mp ex
  norm_num [Fin.sum_univ_two] at h
