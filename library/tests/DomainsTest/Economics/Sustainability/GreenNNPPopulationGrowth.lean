/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Sustainability.GreenNNPPopulationGrowth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the growth of green NNP per person

A worked economy in which every hypothesis of `hasDerivAt_augmentedGreenNNP` holds, so the
theorem is not vacuous: one consumption good valued by the linear utility `u(x) = x₀`, constant
deflators `λ = π = 1`, constant consumption, one capital stock with unit investment price and net
investment `k̇*(s) = e^{a s}` for `a = ρ - z n`, and no value of time. Then `R = ρ + (1 - z) n`, so
`R - n = a`, and augmented green NNP `c₀ + e^{a s}` grows at `a e^{a t}`, as the theorem says.
-/

@[expose] public section

set_option autoImplicit false

namespace DomainsTest.Economics.Sustainability.GreenNNPPopulationGrowth

open Domains.Economics.Sustainability.GreenNNPPopulationGrowth Matrix
open MathlibExt.Probability.FokkerPlanck

/-- The linear utility of the worked economy. -/
def u₀ : (Fin 1 → ℝ) → ℝ := fun x => x 0

/-- Its marginal utility is `1`. -/
theorem marginalUtility_u₀ (x : Fin 1 → ℝ) : grad u₀ x = fun _ => 1 := by
  have h : HasFDerivAt u₀ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) x :=
    hasFDerivAt_apply 0 x
  funext i
  fin_cases i
  simp [grad, pderiv, h.fderiv]

/-- With constant consumption `c₀`, constant deflators and the linear utility, the consumption
prices are constant, so the Divisia condition holds with `Ṗ = 0`. -/
theorem consumptionPrice_const (c₀ : Fin 1 → ℝ) :
    consumptionPrice u₀ (fun _ => c₀) (fun _ => 1) (fun _ => 1) = fun _ _ => 1 := by
  funext s i
  simp [consumptionPrice, marginalUtility_u₀]

/-- **The worked economy satisfies the theorem's hypotheses**, so its conclusion is the growth of
augmented green NNP `c₀ + e^{a s}` at the rate `R - n = a` times augmented net investment
`e^{a t}`. -/
example (ρ z gN t : ℝ) (c₀ : Fin 1 → ℝ) :
    HasDerivAt
      (augmentedGreenNNP u₀ (fun _ => c₀) (fun s (_ : Fin 1) => Real.exp ((ρ - z * gN) * s))
        (fun _ (_ : Fin 1) => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1))
      ((realInterestRate ρ z gN (fun _ => 1) (fun _ => 1) t - gN) *
        augmentedNetInvestment (fun s (_ : Fin 1) => Real.exp ((ρ - z * gN) * s))
          (fun _ (_ : Fin 1) => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) t) t := by
  set a := ρ - z * gN
  have hexp : HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * t) * a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).exp
  have hk : HasDerivAt (fun s (_ : Fin 1) => Real.exp (a * s)) (fun _ => Real.exp (a * t) * a) t :=
    hasDerivAt_pi.2 fun _ => hexp
  refine hasDerivAt_augmentedGreenNNP (cdot := 0) (Ψdot := 0) (ψdot := 0) (lamdot := 0)
    (pindot := 0) (Pdot := 0) (hasDerivAt_const t c₀)
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) c₀).differentiableAt hk (hasDerivAt_const t _)
    (hasDerivAt_const t _) (hasDerivAt_const t _) (hasDerivAt_const t _) one_ne_zero one_ne_zero
    ?_ ?_ (by simp)
  · -- the Hamiltonian `c₀ 0 + e^{a s}` grows at `a e^{a t}`
    have h : HasDerivAt (fun s => c₀ 0 + Real.exp (a * s)) (0 + Real.exp (a * t) * a) t :=
      (hasDerivAt_const t _).add hexp
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [hamiltonian, u₀, dotProduct]
    · simp [dotProduct]
      ring
  · rw [consumptionPrice_const]
    exact hasDerivAt_const t _

/-- The real interest rate of the worked economy is `ρ + (1 - z) n`, since the deflators are
constant. -/
example (ρ z gN t : ℝ) :
    realInterestRate ρ z gN (fun _ => 1) (fun _ => 1) t = ρ + (1 - z) * gN := by
  simp [realInterestRate]

/-- Augmented green NNP is consumption valued at `P` plus augmented net investment. -/
example {m n : ℕ} (u : (Fin m → ℝ) → ℝ) (c : ℝ → Fin m → ℝ) (kdot Ψ : ℝ → Fin n → ℝ)
    (ψ lam pin : ℝ → ℝ) (s : ℝ) :
    augmentedGreenNNP u c kdot Ψ ψ lam pin s =
      consumptionPrice u c lam pin s ⬝ᵥ c s + augmentedNetInvestment kdot Ψ ψ lam pin s :=
  augmentedGreenNNP_eq u c kdot Ψ ψ lam pin s

end DomainsTest.Economics.Sustainability.GreenNNPPopulationGrowth
