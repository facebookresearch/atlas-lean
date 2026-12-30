/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Data.List.Sort
public import Domains.Biology.Epidemiology.ThompsonSamplingVaccineAllocation

/-! # Thompson sampling for metapopulation vaccine allocation -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted

/-- If for every region `i` the functions `S_i`, `I_i`, `R_i` solve the SIR system for `t ≥ 0` with
rates `β_i`, `γ_i` and total population one (`SIR.IsSolution`), then the SIRD step of their values
at `t = 0` is `S_i(0) + S_i'(0) + E_i(S(0))`, `I_i(0) + I_i'(0) + E_i(I(0))` and
`R_i(0) + (1 - λ_i) R_i'(0) + E_i(R(0))`, where `E` is the mobility exchange and `λ_i` the
mortality: an Euler step of the SIR system with a survival factor on recovered removals. It
identifies derivatives, not the solution's values one period later. -/
theorem sirdStep_eq_sirEuler {n : ℕ} (q : Parameters n)
    (S I R : Fin n → ℝ → ℝ)
    (h : ∀ i, MathlibExt.Biology.Epidemiology.SIR.IsSolution
      (q.beta i) (q.gamma i) 1 (S i) (I i) (R i)) :
    sirdStep q (fun i => S i 0, fun i => I i 0, fun i => R i 0) =
      (fun i => S i 0 + deriv (S i) 0 + exchange q (fun j => S j 0) i,
       fun i => I i 0 + deriv (I i) 0 + exchange q (fun j => I j 0) i,
       fun i => R i 0 + (1 - q.mortality i) * deriv (R i) 0 +
         exchange q (fun j => R j 0) i) := by
  ext i <;> simp only [sirdStep,
    (h i).hasDerivAt_susceptible 0 le_rfl |>.deriv,
    (h i).hasDerivAt_infected 0 le_rfl |>.deriv,
    (h i).hasDerivAt_removed 0 le_rfl |>.deriv, div_one] <;> ring

end WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted
