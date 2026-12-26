/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TwoPickComplementarity
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoPickComplementarity

private def both (_ : Fin 1) (a b : Bool) : ℝ := if a && b then 1 else 0
example : mean (fun _ => 1) both (1 / 2) (1 / 2) (1 / 2) = 1 / 2 := by norm_num [mean, both]
example : mean (fun _ => 1) both (1 / 2) (1 / 2) 0 = 0 := by norm_num [mean, both]
