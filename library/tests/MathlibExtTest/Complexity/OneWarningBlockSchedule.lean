/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneWarningBlockSchedule
import Mathlib.Tactic

-- Follow fresh/warned live ticket counts. Every job has ten equally likely
-- outcomes; A has four warning outcomes and B has one. Both have five clean.
private def pay (s : List Bool) :=
  let v := s.foldl (fun (z : ℕ × ℕ × ℕ) a =>
    let w := if a then 4 else 1
    let fee := if a then 1 else 2
    (5*z.1,w*z.1+5*z.2.1,10*z.2.2+10*fee*(z.1+z.2.1))) (1,0,0)
  v.2.2

example : let choices := [[true,true,false,false],[true,false,true,false],
    [false,true,true,false],[false,true,false,true],[false,false,true,true]]
    ∀ s∈choices,pay s<pay [true,false,false,true] := by decide
