/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DelayedLabelReturnGainInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The first non-immediate return requires an exit into the complement,
-- k missed opportunities to redraw this label, then a return. Even all
-- such frequencies can miss alphabet size: 11 versus 37 positive labels.
example (k : ℕ) :
    let raw := fun (n m : ℝ) s g =>
      let a := (1/100)/s; let b := (1/50)/s
      g*(n*a*(s*(1-a))*(1-s*a)^k*(s*a)+m*b*(s*(1-b))*(1-s*b)^k*(s*b))
    7*((1/100)/(15/100):ℝ)+4*((1/50)/(15/100))=1 ∧
      24*((1/100)/(1/2):ℝ)+13*((1/50)/(1/2))=1 ∧
      raw 7 4 (15/100) 1=raw 24 13 (1/2) (5/18) := by
  norm_num; ring
