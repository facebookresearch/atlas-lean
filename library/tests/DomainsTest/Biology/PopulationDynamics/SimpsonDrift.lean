/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.SimpsonDrift
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Convexity Domains.Biology.Ecology.InverseSimpson
open Domains.Biology.PopulationDynamics.SimpsonDrift

namespace DomainsTest.Biology.PopulationDynamics.SimpsonDrift

private noncomputable def skew : StdSimplex ℝ (Fin 2) :=
  StdSimplex.duple 0 1 (s := 1 / 4) (t := 3 / 4) (by norm_num) (by norm_num) (by norm_num)

example : (inverseSimpson skew)⁻¹ = 5 / 8 := by
  rw [simpson_two]
  norm_num [skew, Finsupp.single_apply]

example : frequencyCovariance skew 0 0 = 3 / 8 ∧ frequencyCovariance skew 0 1 = -3 / 8 := by
  norm_num [frequencyCovariance, skew, Finsupp.single_apply]

-- Immigration into a monodominant community can give negative drift.
example : simpsonDrift (StdSimplex.single (0 : Fin 2)) (StdSimplex.single 1) 1 0 = -2 := by
  rw [simpsonDrift_eq, simpson_two]
  norm_num [Fin.sum_univ_two, Finsupp.single_apply]

-- The contrast, not either absolute selection coefficient, controls the two-species bound.
example : 0 ≤ simpsonDrift skew skew 0 ![5, 3] := by
  apply simpsonDrift_two_nonneg
  norm_num

example : simpsonDrift skew skew 0 ![5, 0] = -3 / 16 := by
  rw [simpsonDrift_two]
  norm_num [skew, Finsupp.single_apply]

example (x : StdSimplex ℝ (Fin 3)) : 0 ≤ simpsonDrift x x 0 ![1 / 2, 0, -1 / 2] := by
  apply simpsonDrift_nonneg
  intro i
  fin_cases i <;> norm_num

end DomainsTest.Biology.PopulationDynamics.SimpsonDrift
