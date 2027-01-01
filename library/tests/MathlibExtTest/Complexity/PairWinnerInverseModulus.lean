/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairWinnerInverseModulus
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- In the worst allowable pair of selectors (floor 1/8), hidden distance
-- one third is attainable. Compute the complete selected-bit experiment
-- including equal candidates rather than just substituting in the bound.
example :
    let coin := fun p : ℝ => fun b : Bool => if b then p else 1-p
    let out := fun p x : ℝ => ∑ i : Bool,∑ j : Bool,coin p i*coin p j*
      (if i=j then (if i then 1 else 0) else x)
    out (2/3) (1/8)=out (1/3) (7/8) ∧
      ∀ d : ℝ,1/3<d → ¬2*d≤(1-2*(1/8))*(1-d^2) := by
  intro coin out; constructor
  · norm_num [out,coin,Fintype.sum_bool]
  · intro d h no; nlinarith only [no,h,sq_nonneg (d-1/3)]
