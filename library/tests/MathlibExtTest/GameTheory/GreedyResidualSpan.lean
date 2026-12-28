/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GreedyResidualSpan
import Mathlib.Tactic

open MathlibExt.GameTheory.GreedyResidualSpan

example : backup (1 / 2) (fun (_ : Unit) (_ : Unit) => 3) (fun _ _ => ())
    (fun _ => 6) () () = 6 := by
  norm_num [backup]
