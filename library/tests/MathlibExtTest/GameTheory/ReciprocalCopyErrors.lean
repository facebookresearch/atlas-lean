/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ReciprocalCopyErrors
import Mathlib.Tactic

open MathlibExt.GameTheory.ReciprocalCopyErrors

example : step (1 / 4) (1 / 2) (fun a b => if a && b then 1 else 0) true false = 3 / 8 := by
  norm_num [step]
