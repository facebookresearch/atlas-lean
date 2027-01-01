/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeRatioQuotaInitialSegment
import Mathlib.Tactic

-- Stop at quota k or k+1 with a fair success coin. Count its failure
-- words ending in the final success, using integer binomial counts.
-- Matching two consecutive increments up to scale is exactly matching
-- three readings by an affine calibration. A fourth reading separates.
example :
    let mass := fun (k a b n : ℕ) => ((2*(b-a)*(n+k-1).choose n+a*(n+k).choose n : ℕ):ℚ)/2^(n+k+1)
    let meter := fun k a b n => (n+1:ℕ)*mass k a b (n+1)/mass k a b n
    let inc := fun k a b n => meter k a b (n+1)-meter k a b n
    0 < inc 3 9 13 0 ∧ 0 < inc 2 3 7 0 ∧
      inc 3 9 13 0*inc 2 3 7 1=inc 3 9 13 1*inc 2 3 7 0 ∧
      inc 3 9 13 0*inc 2 3 7 2≠inc 3 9 13 2*inc 2 3 7 0 := by
  intro mass meter inc; norm_num [inc,meter,mass,Nat.choose_succ_succ]
