/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.VolunteerSupport
import Mathlib.Tactic

open MathlibExt.GameTheory.VolunteerSupport

example : Nash (fun _ : Fin 2 => 1 / 3) (fun i => if i=0 then 0 else 1) := by
  apply (certain _ _ (by intro i; norm_num) (by intro i; fin_cases i <;> norm_num [Set.mem_Icc]) 0
    (by simp)).2
  intro i hi; simp [hi]
