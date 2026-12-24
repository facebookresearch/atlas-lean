/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SEQAIJRControlReproduction
import Mathlib.Tactic.NormNum

/-! # Tests for the SEQAIJR next-generation calculation and threshold boundaries -/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.SEQAIJRControlReproduction

open Domains.Biology.Epidemiology.SEQAIJRControlReproduction

private noncomputable def rates : Parameters where
  Λ := 7
  μ := 1
  β := 1
  rQ := 1
  rA := 1
  rJ := 1
  γ₁ := 1
  γ₂ := 1
  k₁ := 1
  k₂ := 1
  p := 1 / 2
  σ₁ := 1
  σ₂ := 1
  σ₃ := 1
  σ₄ := 1
  δ := 1

-- Both quarantined and isolated individuals contribute to the numerator and denominator.
example : field rates ![2, 1, 2, 0, 0, 3, 2] 1 = -2 := by
  norm_num [field, rates, Parameters.a, Fin.sum_univ_succ]

example : field rates ![7, 0, 0, 0, 0, 0, 0] = 0 := by
  apply (diseaseFree_iff rates (by norm_num [rates]) 7 0).2
  norm_num [rates]

-- This checks the spectral quantity, not just the closed expression.
example : MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (infectionMatrix rates) (transferMatrix rates) = 11 / 36 := by
  rw [R0_eq_abs_Rc] <;>
    norm_num [Rc, Parameters.quarantineWeight, Parameters.otherWeight, Parameters.symptomaticWeight,
      Parameters.a, Parameters.q, Parameters.s, Parameters.i, Parameters.j, rates]

-- Both intervention formulas are tested against independently evaluated derivatives.
example : deriv (fun g => Rc { rates with γ₁ := g }) rates.γ₁ = 5 / 108 := by
  rw [(hasDerivAt_Rc_quarantine rates (by norm_num [Parameters.a, rates])
    (by norm_num [Parameters.q, rates]) (by norm_num [rates])).deriv]
  norm_num [quarantineThreshold, Parameters.otherWeight, Parameters.symptomaticWeight,
    Parameters.a, Parameters.q, Parameters.s, Parameters.i, Parameters.j, rates]

example : deriv (fun g => Rc { rates with γ₂ := g }) rates.γ₂ = -(1 / 162) := by
  rw [(hasDerivAt_Rc_isolation rates (by norm_num [Parameters.i, rates])
    (by norm_num [Parameters.j, rates]) (by norm_num [rates])).deriv]
  norm_num [isolationThreshold, Parameters.a, Parameters.i, Parameters.j, rates]

-- Equality is neutral; strict positivity of the quarantine threshold is not a general law.
example : let P := { rates with rQ := 3 / 8 }
    deriv (fun g => Rc { P with γ₁ := g }) P.γ₁ = 0 := by
  let P := { rates with rQ := 3 / 8 }
  apply ((quarantine_threshold P (by norm_num [P, rates]) (by norm_num [P, Parameters.a, rates])
    (by norm_num [P, Parameters.q, rates]) (by norm_num [P, rates])).2.1).2
  norm_num [P, quarantineThreshold, Parameters.otherWeight, Parameters.symptomaticWeight,
    Parameters.q, Parameters.s, Parameters.i, Parameters.j, rates]

example : quarantineThreshold { rates with k₁ := 1 / 10 } = -(9 / 44) := by
  norm_num [quarantineThreshold, Parameters.otherWeight, Parameters.symptomaticWeight,
    Parameters.q, Parameters.s, Parameters.i, Parameters.j, rates]

-- With no symptomatic pathway, isolation has zero derivative even strictly below its threshold.
example : let P := { rates with p := 1 }
    P.rJ < isolationThreshold P ∧ deriv (fun g => Rc { P with γ₂ := g }) P.γ₂ = 0 := by
  let P := { rates with p := 1 }
  constructor
  · norm_num [isolationThreshold, Parameters.j, rates]
  · rw [(hasDerivAt_Rc_isolation P (by norm_num [P, Parameters.i, rates])
      (by norm_num [P, Parameters.j, rates]) (by norm_num [P, rates])).deriv]
    norm_num [P, rates]

end DomainsTest.Biology.Epidemiology.SEQAIJRControlReproduction
