/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WardropOffsetBands
import Mathlib.Tactic

open MathlibExt.GameTheory.WardropOffsetBands

example :
    Path (fun (_ : Unit) (_ : Bool) => True) (fun _ i => if i then 3 else 1) false true 2 := by
  have e := @Path.cons Unit Bool (fun _ _ => True) (fun _ i => if i then 3 else 1)
    false true true () trivial 0 (Path.nil true)
  norm_num at e; exact e
