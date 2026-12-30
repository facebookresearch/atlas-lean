/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoLevelPoissonHurdleRange
import Mathlib.Tactic

open Real Set InformationTheory

-- If half the observations are positive and all those positives are singletons,
-- no active/structural-zero mixture with positive Poisson rate explains the table.
example (a q : ℝ) (ha : a∈Ioc (0:ℝ) 1) (hq : q∈Ioo (0:ℝ) 1)
    (occ : a*(1-q)=1/2) : a*negMulLog q≠1/2 := by
  intro single
  have cert := (two_level_poisson_hurdle_range (1/2) (by constructor <;> norm_num)).2 (1/2)
  have e := (cert.2 (a,q) ⟨ha,hq,occ,single⟩).1.2
  have l := log_lt_sub_one_of_pos (by norm_num : 0<(2:ℝ)) (by norm_num)
  norm_num [negMulLog_def,log_div] at e; linarith
