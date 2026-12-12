/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.VectorBiasMalariaTreatment

/-! Regression tests for the state ordering and the threshold at the no-intervention boundary. -/

namespace DomainsTest.Biology.Epidemiology.VectorBiasMalariaTreatment

open Domains.Biology.Epidemiology.VectorBiasMalariaTreatment

private noncomputable def neutral : Params where
  lambdaH := 1
  lambdaV := 1
  muH := 1
  muV := 1
  betaH := 2
  betaV := 1
  bias := 1
  delta0 := 1
  delta1 := 1
  u1 := 0
  u2 := 0
  a := 0

private theorem neutral_admissible : neutral.Admissible := by
  constructor <;> norm_num [neutral]

example : diseaseFree neutral = ![1, 0, 1, 0] := by
  simp [diseaseFree, neutral, vectorRemoval]

example : field neutral ![1, 0, 1, 0] = 0 := by
  ext i
  fin_cases i <;> norm_num [field, neutral, vectorRemoval]

example : reproductionNumber neutral = 1 := by
  rw [reproductionNumber_eq_sqrt neutral_admissible]
  norm_num [neutral, humanRemoval, vectorRemoval]

example : ¬ (infectionMatrix neutral - transitionMatrix neutral).IsHurwitz := by
  rw [infectedBlock_isHurwitz_iff neutral_admissible, reproductionNumber_eq_sqrt neutral_admissible]
  norm_num [neutral, humanRemoval, vectorRemoval]

end DomainsTest.Biology.Epidemiology.VectorBiasMalariaTreatment
