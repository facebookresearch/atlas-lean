/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.KnifeCallingFractions
import Mathlib.Tactic

open MathlibExt.GameTheory.KnifeCallingFractions

example : Attains 2 1 (fun _ => 1 / 2) (1 / 4) := by
  refine ⟨by decide, fun i => if i=0 then 1 else 1 / 2, by simp, ?_, by norm_num⟩
  intro i hi; interval_cases i; norm_num [Set.mem_Icc]
