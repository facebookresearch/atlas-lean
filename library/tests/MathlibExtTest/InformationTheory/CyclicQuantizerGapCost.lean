/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicQuantizerGapCost
import Mathlib.Tactic

open InformationTheory Finset

-- On an eight-cycle, gaps three and five tie the uniform four-and-four placement.
-- The exact equality test, not just direct computation, certifies optimality.
example : let D := fun n : ℕ => ∑ i ∈ range n, min i (n-i)
    let g := fun b : Bool => if b then 3 else 5
    (∑ i, (D (g i) : ℤ)) = 8 ∧
      ∀ f : Bool → ℕ, (∑ i, (f i : ℤ)) = 8 → 8 ≤ ∑ i, (D (f i) : ℤ) := by
  intro D g
  have h := sum_min_range_sub_ge_and_eq_iff g 2
  have win := h.2.2.mpr (by intro b; cases b <;> decide)
  constructor
  · convert win.symm using 1; norm_num [g,Fintype.sum_bool]
  · intro f n; have low := (sum_min_range_sub_ge_and_eq_iff f 2).2.1
    change (2:ℤ)*(∑ i, (f i:ℤ))-(Fintype.card Bool:ℤ)*2^2 ≤ _ at low
    rw [n] at low; convert low using 1; norm_num
