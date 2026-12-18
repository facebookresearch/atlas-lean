/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DivisorSeatMargin
import Mathlib.Tactic

open MathlibExt.GameTheory.DivisorSeatMargin

example : Path (fun _ : Bool => 1) 1 (fun b => if b then 2 else 0) := by
  convert (Path.nil (fun _ : Bool => 1)).step false true (by decide) (by decide) using 1
  funext b; cases b <;> rfl
