/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EpidemicCoalescent
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for the coalescent rate under SIR epidemic dynamics: numerical values of the pair
count, the exact and large-prevalence coalescence rates and the effective population size, the
ratio between the two rates, and an epidemic with nonzero transmission on which the bundled
theorem applies. -/

open Real

namespace DomainsTest.Biology.Epidemiology.EpidemicCoalescent

open Domains.Biology.Epidemiology.EpidemicCoalescent
open MathlibExt.Biology.Epidemiology.SIR (IsSolution)

/-- `C(4, 2) = 6` and `C(2, 2) = 1`. -/
theorem pairCount_values : pairCount 4 = 6 ∧ pairCount 2 = 1 := by
  norm_num [pairCount]

/-- With incidence `10`, three lineages and prevalence `5`, the coalescence rate is
`10 · C(3,2) / C(5,2) = 10 · 3 / 10 = 3`. -/
theorem coalescenceRate_value : coalescenceRate 10 3 5 = 3 := by
  norm_num [coalescenceRate, pairCount]

/-- The large-prevalence rate at the same values is `C(3,2) · 2 · 10 / 25 = 12/5`, strictly
below the exact rate `3`. -/
theorem approxCoalescenceRate_value : approxCoalescenceRate 10 3 5 = 12 / 5 := by
  norm_num [approxCoalescenceRate, pairCount]

/-- The two rates differ by the factor `I / (I - 1) = 5 / 4`, as
`coalescenceRate_eq_approx_mul` gives. -/
theorem coalescenceRate_div_approx_value :
    coalescenceRate 10 3 5 / approxCoalescenceRate 10 3 5 = 5 / 4 := by
  rw [coalescenceRate_value, approxCoalescenceRate_value]
  norm_num

/-- At transmission rate `2`, susceptible fraction `1/2` and prevalence `10`, the effective
population size is `10 / (2 · 2 · 1/2) = 5`. -/
theorem effectivePopulationSize_value : effectivePopulationSize 2 (1 / 2) 10 = 5 := by
  norm_num [effectivePopulationSize]

/-- The SIR rate at those values is the Kingman rate `C(3,2) / 5 = 3/5` of that effective size,
the instance of `approxCoalescenceRate_sir_eq_kingman` at `β = 2`, `S = 1/2`, `I = 10`. -/
theorem approxCoalescenceRate_sir_value :
    approxCoalescenceRate (2 * (1 / 2) * 10) 3 10 = 3 / 5 ∧
      pairCount 3 / effectivePopulationSize 2 (1 / 2) 10 = 3 / 5 := by
  constructor
  · norm_num [approxCoalescenceRate, pairCount]
  · norm_num [effectivePopulationSize, pairCount]

/-- Susceptible hosts of the logistic SI epidemic in a population of `4`. -/
noncomputable def logisticSusceptible (t : ℝ) : ℝ := 4 / (1 + exp (4 * t))

/-- Infected hosts of the logistic SI epidemic in a population of `4`. -/
noncomputable def logisticInfected (t : ℝ) : ℝ := 4 * exp (4 * t) / (1 + exp (4 * t))

/-- **An epidemic with nonzero transmission.** The logistic SI curve solves the
Kermack–McKendrick system with `β = 4`, `γ = 0` and population size `N = 4`, read as host
counts: `X + I = 4` throughout. -/
theorem isSolution_logistic :
    IsSolution 4 0 4 logisticSusceptible logisticInfected (fun _ => 0) := by
  have hu : ∀ t : ℝ, HasDerivAt (fun s : ℝ => exp (4 * s)) (4 * exp (4 * t)) t := fun t => by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul (4 : ℝ)).exp)
  have hd : ∀ t : ℝ, (1 : ℝ) + exp (4 * t) ≠ 0 := fun t => by positivity
  have hden : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 + exp (4 * s)) (4 * exp (4 * t)) t :=
    fun t => (hu t).const_add 1
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · have h := (hasDerivAt_const t (4 : ℝ)).div (hden t) (hd t)
    unfold logisticSusceptible logisticInfected
    convert h using 1
    field_simp
    ring
  · have h := ((hu t).const_mul (4 : ℝ)).div (hden t) (hd t)
    unfold logisticSusceptible logisticInfected
    convert h using 1
    field_simp
    ring
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- **The bundled theorem applies to that epidemic.** At `t = 0` the susceptible fraction is
`1/2` and the prevalence is `2`, so `coalescence_rate_under_sir_dynamics` gives the Kingman
form of the large-prevalence rate there. -/
theorem approxCoalescenceRate_logistic :
    approxCoalescenceRate (4 * (logisticSusceptible 0 / 4) * logisticInfected 0) 3
        (logisticInfected 0) =
      pairCount 3 / effectivePopulationSize 4 (logisticSusceptible 0 / 4)
        (logisticInfected 0) :=
  (coalescence_rate_under_sir_dynamics (A := 3) (N₀ := 1) (r := 1) (D := 1)
    isSolution_logistic le_rfl (by norm_num [logisticInfected])
    (by norm_num [logisticInfected]) (by norm_num) (by norm_num [logisticSusceptible])
    (by norm_num [pairCount]) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.1

end DomainsTest.Biology.Epidemiology.EpidemicCoalescent
