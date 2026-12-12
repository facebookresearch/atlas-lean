/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NestedThresholdScoreWeights
import Mathlib.Tactic

open Finset InformationTheory

-- Three equiprobable ordinal categories with scores -1, 0, 1 require both
-- threshold coefficients to be 3/2 for an efficient locally unbiased reading.
example (a : ℕ → ℝ) : let p := fun _ : ℕ => (1/3:ℝ)
    let s := fun i : ℕ => (i:ℝ)-1
    let E := fun (f : ℕ → ℝ) => ∑ i ∈ range 3,p i*f i
    let bit := fun j i : ℕ => if j < i then (1:ℝ) else 0
    let H := fun i => ∑ j ∈ range 2,a j*(bit j i-E (bit j))
    E (fun i => s i*H i)=1 → E (fun i => H i^2)≤3/2 → a 0=3/2 ∧ a 1=3/2 := by
  intro p s E bit H norm risk
  have h := (nested_threshold_score_weights 2 p s (by intros; norm_num [p])
    (by norm_num [p,sum_range_succ]) (by norm_num [p,s,sum_range_succ])
    (by norm_num [p,s,sum_range_succ])).2.2 a norm
  have e := h.2.2.mp (by convert risk using 1; norm_num [p,s,sum_range_succ])
  constructor
  · have z := e 0 (by decide); norm_num [p,s,sum_range_succ] at z; exact z
  · have z := e 1 (by decide); norm_num [p,s,sum_range_succ] at z; exact z
