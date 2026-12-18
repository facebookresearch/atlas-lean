/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredSEQIR.ReproductionNumber

/-!
# Tests for the basic reproduction number of the age-structured SEQIR model

The hypotheses of `basic_reproduction_number` hold together for unit rates, `U(a) = e^{-a}`,
`k₁ ≡ 1` and `k₂ ≡ 12` (non-vacuity), and its conclusions then give `R₀ = 8 / 3`, a steady state
at the level `h = 5 / 3 = μ (R₀ - 1)`, and the derivative of `V` along the disease-free
solution.
-/

open MeasureTheory Set Filter Real

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSEQIR.ReproductionNumber

open Domains.Biology.Epidemiology.AgeStructuredSEQIR

/-- Unit rates `μ₁ = q₁ = γ₁ = γ₂ = γ = 1`. -/
def unitRates : Rates := ⟨1, 1, 1, 1, 1⟩

/-- With unit rates, `U(a) = e^{-a}`, `k₁ ≡ 1` and `k₂ ≡ 12`, `basic_reproduction_number` applies
and gives `R₀ = 8 / 3`, the steady state of level `5 / 3`, and the derivative of `V` at time `1`
along the disease-free solution `s ≡ 1`, `e = q = i ≡ 0`, in the form
`(∫₀^∞ α₁ s k₁ - 1) ∫₀^∞ k₂ i U`. -/
theorem unitRates_example :
    reproductionFunctional unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 1) (fun _ => 12) 0 =
      8 / 3 ∧
    IsSteadyState unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 1) (fun _ => 12)
      (susceptibleProfile (fun _ => 1) (5 / 3))
      (fun a => 5 / 3 * exposedProfile unitRates (fun _ => 1) (5 / 3) a)
      (fun a => 5 / 3 * quarantinedProfile unitRates (fun _ => 1) (5 / 3) a)
      (fun a => 5 / 3 * infectiousProfile unitRates (fun _ => 1) (5 / 3) a) ∧
    HasDerivAt (lyapunovFunctional unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 12)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0))
      (((∫ a in Ioi 0, lyapunovWeight₁ unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 12) a *
        1 * 1) - 1) * ∫ b in Ioi 0, (12 : ℝ) * 0 * (1 * exp (-(1 * b)))) 1 := by
  have hk₂U : IntegrableOn (fun x => (fun _ => (12 : ℝ)) x * (fun a => 1 * exp (-(1 * a))) x)
      (Ioi 0) := (IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0)
        (fun x _ => by ring_nf) measurableSet_Ioi).const_mul 12
  have hα₃ := integrableOn_lyapunovWeight₃_of_pos (p := unitRates)
    (U := fun a => 1 * exp (-(1 * a))) (k₂ := fun _ => 12) one_pos continuous_const
    (by fun_prop) (fun _ _ => by norm_num) (fun _ _ => by positivity) hk₂U
  have hR₀ := (reproductionFunctional_constant (p := unitRates) zero_le_one zero_le_one
    zero_le_one zero_le_one zero_le_one one_pos le_rfl 12).1
  obtain ⟨-, hend, -, hlyap, hconst⟩ := basic_reproduction_number (p := unitRates)
    (U := fun a => 1 * exp (-(1 * a))) (k₁ := fun _ => 1) (k₂ := fun _ => 12) zero_le_one
    zero_le_one zero_le_one zero_le_one zero_le_one continuous_const continuous_const
    (by fun_prop) (fun _ _ => zero_le_one) (fun _ _ => by norm_num) (fun _ _ => by positivity)
    hk₂U hα₃ hR₀
  obtain ⟨-, -, hR, -⟩ := hconst 1 one_pos 12
  have hF : reproductionFunctional unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 1)
      (fun _ => 12) (5 / 3) = 1 := by
    rw [(reproductionFunctional_constant (p := unitRates) zero_le_one zero_le_one zero_le_one
      zero_le_one zero_le_one one_pos (by norm_num) 12).2]
    norm_num [unitRates]
  refine ⟨by rw [hR]; norm_num [unitRates],
    ((hend _ _ _ _).2 ⟨5 / 3, by norm_num, hF, fun a _ => ⟨rfl, rfl, rfl, rfl⟩⟩).1, ?_⟩
  have hsol : IsSolution unitRates (fun a => 1 * exp (-(1 * a))) (fun _ => 1) (fun _ => 12)
      (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) :=
    { s_zero := fun _ _ => rfl
      e_zero := fun _ _ => rfl
      q_zero := fun _ _ => rfl
      i_zero := fun _ _ => rfl
      continuousWithinAt_s := fun _ _ => continuousWithinAt_const
      continuousWithinAt_e := fun _ _ => continuousWithinAt_const
      continuousWithinAt_q := fun _ _ => continuousWithinAt_const
      continuousWithinAt_i := fun _ _ => continuousWithinAt_const
      differentiableAt_age := fun _ _ _ _ => by simp
      differentiableAt_time := fun _ _ _ _ => by simp
      pde_s := fun _ _ _ _ => by simp [forceOfInfection]
      pde_e := fun _ _ _ _ => by simp [forceOfInfection]
      pde_q := fun _ _ _ _ => by simp
      pde_i := fun _ _ _ _ => by simp }
  exact (hlyap _ _ _ _ 0 hsol (fun _ _ _ _ => by norm_num) (fun _ _ _ _ => by simp) 1
    one_pos).1

end DomainsTest.Biology.Epidemiology.AgeStructuredSEQIR.ReproductionNumber
