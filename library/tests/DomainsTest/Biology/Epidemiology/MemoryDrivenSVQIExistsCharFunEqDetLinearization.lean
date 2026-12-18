/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MemoryDrivenSVQIExistsCharFunEqDetLinearization
import Domains.Biology.Epidemiology.MemoryDrivenSVQI
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the characteristic function of the linearization at an endemic equilibrium

This module exercises `Domains.Biology.Epidemiology.MemoryDrivenSVQIExistsCharFunEqDetLinearization.exists_charFun_eq_det_linearization`
on the non-degenerate two-equilibria parameters: it builds the endemic equilibrium at prevalence
`1/5` from the double root of the endemic cubic and checks that one coefficient set works for all
frequencies at window `2` and delay `1`, and at the imaginary frequency for window `1` and
delay `0`.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.MemoryDrivenSVQIExistsCharFunEqDetLinearization

open Domains.Biology.Epidemiology.MemoryDrivenSVQI
open Domains.Biology.Epidemiology.MemoryDrivenSVQIExistsCharFunEqDetLinearization

example : IsEndemicEquilibrium twoEquilibriaParams
    (endemicState twoEquilibriaParams (1 / 5)) := by
  have hP : twoEquilibriaParams.Admissible := twoEquilibriaParams_admissible
  have hIpos : (0 : ℝ) < 1 / 5 := by norm_num
  have heval : (endemicCubic twoEquilibriaParams).eval (1 / 5) = 0 := by
    norm_num [endemicCubic_twoEquilibriaParams_eval]
  have heq : IsEquilibrium twoEquilibriaParams
      (endemicState twoEquilibriaParams (1 / 5)) := by
    rw [isEquilibrium_endemicState_iff hP hIpos]
    exact heval
  have h3 : (endemicState twoEquilibriaParams (1 / 5)) 3 = 1 / 5 := by
    simp [endemicState]
  exact ⟨heq, by rw [h3]; norm_num⟩

example :
    ∃ c : CharCoeffs,
      (∀ ζ : ℂ, charFun c 2 1 ζ = Matrix.det (ζ • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        Matrix.of (fun i j => ((fderiv ℝ
          (field twoEquilibriaParams ((endemicState twoEquilibriaParams (1 / 5)) 3))
          (endemicState twoEquilibriaParams (1 / 5)) (Pi.single j 1) i : ℝ) : ℂ)) -
        ((1 - Complex.exp (-ζ * (2 : ℝ))) / (ζ * (2 : ℝ)) *
          Complex.exp (-ζ * (1 : ℝ))) •
          Matrix.of (fun i j => if j = 3 then ((deriv (fun m => field twoEquilibriaParams m
            (endemicState twoEquilibriaParams (1 / 5))) ((endemicState twoEquilibriaParams
            (1 / 5)) 3) i : ℝ) : ℂ) else 0))) ∧
      charFun c 1 0 Complex.I = Matrix.det ((Complex.I : ℂ) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        Matrix.of (fun i j => ((fderiv ℝ
          (field twoEquilibriaParams ((endemicState twoEquilibriaParams (1 / 5)) 3))
          (endemicState twoEquilibriaParams (1 / 5)) (Pi.single j 1) i : ℝ) : ℂ)) -
        ((1 - Complex.exp (-(Complex.I : ℂ) * (1 : ℝ))) /
          ((Complex.I : ℂ) * (1 : ℝ)) * Complex.exp (-(Complex.I : ℂ) * (0 : ℝ))) •
          Matrix.of (fun i j => if j = 3 then ((deriv (fun m => field twoEquilibriaParams m
            (endemicState twoEquilibriaParams (1 / 5))) ((endemicState twoEquilibriaParams
            (1 / 5)) 3) i : ℝ) : ℂ) else 0)) := by
  have hP : twoEquilibriaParams.Admissible := twoEquilibriaParams_admissible
  have hIpos : (0 : ℝ) < 1 / 5 := by norm_num
  have heval : (endemicCubic twoEquilibriaParams).eval (1 / 5) = 0 := by
    norm_num [endemicCubic_twoEquilibriaParams_eval]
  have heq : IsEquilibrium twoEquilibriaParams
      (endemicState twoEquilibriaParams (1 / 5)) := by
    rw [isEquilibrium_endemicState_iff hP hIpos]
    exact heval
  have h3 : (endemicState twoEquilibriaParams (1 / 5)) 3 = 1 / 5 := by
    simp [endemicState]
  have hx : IsEndemicEquilibrium twoEquilibriaParams
      (endemicState twoEquilibriaParams (1 / 5)) := ⟨heq, by rw [h3]; norm_num⟩
  obtain ⟨c, hc⟩ := exists_charFun_eq_det_linearization hP hx
  exact ⟨c, fun ζ => hc 2 1 ζ, hc 1 0 Complex.I⟩

end DomainsTest.Biology.Epidemiology.MemoryDrivenSVQIExistsCharFunEqDetLinearization
