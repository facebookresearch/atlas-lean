/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CofactorAttributableFractions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the attributable fractions of susceptibility and infectivity cofactors

Two act types of unit rate and unit baseline probability:

* with cofactors `a = (2, 1)` and `c = (1, 3)`, no type carries both, the incidences are
  `Λ = 5`, `Λ¬a = 4`, `Λ¬c = 3`, `Λ¬ac = 2`, and `1/5 + 2/5 = 3/5` is the equality case;
* with `a = (2, 1)` and `c = (3, 1)`, the first type carries both, `Λ = 7`, and the gap is
  `2/7 = (1 · 1 · 1 · 2)/7`.
-/

open Domains.Biology.Epidemiology.CofactorAttributableFractions

-- Without an act type carrying both cofactors, the single fractions add up to the joint one.
example :
    pafSus (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) ![2, 1] ![1, 3] = 1 / 5 ∧
      pafInf (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) ![2, 1] ![1, 3] = 2 / 5 ∧
      pafSusInf (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) ![2, 1] ![1, 3] = 3 / 5 := by
  simp only [pafSus, pafInf, pafSusInf, incidence, Fin.sum_univ_two, Pi.one_apply]
  norm_num

-- With an act type carrying both cofactors, the gap is the incidence counted by both
-- single-cofactor comparisons, normalized by the total incidence.
example :
    pafSus (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) ![2, 1] ![3, 1] +
        pafInf (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) ![2, 1] ![3, 1] -
        pafSusInf (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) ![2, 1] ![3, 1] = 2 / 7 := by
  have h := ((attributableFractions_cofactors (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) ![2, 1]
    ![3, 1] (fun _ => zero_le_one) (fun _ => one_pos) (by intro τ; fin_cases τ <;> norm_num)
    (by intro τ; fin_cases τ <;> norm_num)
    (by simp only [incidence, Fin.sum_univ_two]; norm_num)).2.1.1)
  rw [h]
  simp only [incidence, Fin.sum_univ_two]
  norm_num

-- Half the acts under a threefold cofactor double the average risk.
example : averageRelativeRisk (1 / 2) 3 = 2 := by
  norm_num [averageRelativeRisk]

-- At zero incidence the fractions take the totalized value `1`, an algebraic convention.
example : pafSus (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 1) ![2, 1] ![1, 3] = 1 := by
  simp [pafSus, incidence]
