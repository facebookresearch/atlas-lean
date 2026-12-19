/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.CriticalBirthDeathSample

/-! # Tests for the sampled critical birth–death genealogy -/

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.CriticalBirthDeathSampleWanted

example :
    iIndepFun (fun i : Fin 2 => fun u => nodeDepths 1 (2 / 4) 4 4 3 u i)
      (conditionedLaw 1 (2 / 4) 4 3) := by
  simpa only [mul_one] using
    (nodeDepths_iid 4 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)).1

example (i : Fin 2) :
    HasLaw (fun u => nodeDepths 1 (2 / 4) 4 4 3 u i) (nodeDepthLaw 2 1)
      (conditionedLaw 1 (2 / 4) 4 3) := by
  simpa only [mul_one] using
    (nodeDepths_iid 4 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)).2.1 i

example :
    Measure.map (nodeDepths 1 (2 / 4) 4 4 3) (conditionedLaw 1 (2 / 4) 4 3) =
      Measure.map (nodeDepths 2 1 1 1 3) (conditionedLaw 2 1 1 3) := by
  simpa only [mul_one] using
    (nodeDepths_iid 4 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)).2.2

example :
    Measure.map (nodeDepths 1 (2 / 4) 4 4 1) (conditionedLaw 1 (2 / 4) 4 1) =
      Measure.map (nodeDepths 2 1 1 1 1) (conditionedLaw 2 1 1 1) := by
  simpa only [mul_one] using
    (nodeDepths_iid 4 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)).2.2
