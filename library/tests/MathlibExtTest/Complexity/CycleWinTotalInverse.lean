/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CycleWinTotalInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let b := fun i : ℕ => if i<2 then (3/2:ℝ) else 1/2
    ¬∃ w : ℕ → ℝ,(∀ i≤4,0<w i) ∧ w 4=w 0 ∧ ∀ i<4,
      let j := if i+1=4 then 0 else i+1
      1-w i/(w i+w (i+1))+w j/(w j+w (j+1))=b i := by
  intro b fits
  obtain ⟨_,span⟩ := (cycle_win_total_inverse 4 (by decide) b).1.mp fits
  let d := fun k => ∑ i∈range k,(b i-1)
  have low : (range 4).inf' (by decide) d≤d 0 := inf'_le d (by decide)
  have high : d 2≤(range 4).sup' (by decide) d := le_sup' d (by decide)
  have v : d 0=0 := by simp [d]
  have u : d 2=1 := by norm_num [d,b,sum_range_succ]
  change (range 4).sup' _ d-(range 4).inf' _ d<1 at span; linarith only [u,v,span,high,low]
