/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinMiettinen
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Miettinen's formula under confounding

This module holds the risk ratio standardized to the exposed and the real-valued algebraic
identity showing that Miettinen's formula with the exposure prevalence among cases and that risk
ratio equals the causal population attributable fraction over a finite stratum type whenever
$P(z) > 0$, $e(z) < 1$, $r_0(z) \ge 0$, $\sum_z P(z) e(z) r_0(z) > 0$, and
$\sum_z P(z) e(z) r_1(z) > 0$, with no assumption on confounding. The probabilistic strata model
($\sum_z P(z) = 1$, $0 < e(z) < 1$, $r_0(z), r_1(z) \in [0, 1]$) is a special case.

## References

* O. S. Miettinen, "Proportion of disease caused or prevented by a given exposure,
  trait or intervention", Am. J. Epidemiol. 99 (1974) 325–332.
* exposition in A. Khosravi, M. Nazemipour, T. Shinozaki and M. A. Mansournia,
  "Population attributable fraction in textbooks: Time to revise" (2021), formulas (4) and (5).
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted

open Domains.Biology.StatisticalGenetics.PopulationAttributableFraction

variable {𝒵 : Type*} [Fintype 𝒵]

/-- The risk ratio standardized to the exposed, `∑_z P(z) e(z) r₁(z) / ∑_z P(z) e(z) r₀(z)`. It is
meaningful when `∑_z P(z) e(z) r₀(z) > 0`; a zero denominator gives `0` by Lean's convention
`x / 0 = 0`. -/
noncomputable def exposedStandardizedRR (pz e r₀ r₁ : 𝒵 → ℝ) : ℝ :=
  (∑ z, pz z * e z * r₁ z) / ∑ z, pz z * e z * r₀ z

/-- **Miettinen's formula under confounding** (Miettinen 1974; Khosravi et al. 2021). Over a
finite stratum type, for real functions `P, e, r₀, r₁` satisfying `P(z) > 0`, `e(z) < 1`,
`r₀(z) ≥ 0`, `∑_z P(z) e(z) r₀(z) > 0`, and `∑_z P(z) e(z) r₁(z) > 0`, Miettinen's formula with the
exposure prevalence among cases and the risk ratio standardized to the exposed equals the causal
attributable fraction (as a real-valued identity, with no assumption on confounding; the
probabilistic strata model with `∑_z P(z) = 1`, `0 < e(z) < 1`, and `r₀(z), r₁(z) ∈ [0, 1]` is a
special case).

Source: Khosravi et al. (2021), on plugging in the risk ratio standardized to the exposed. -/
public theorem miettinen_exposedRR_eq_causalPAF (pz e r₀ r₁ : 𝒵 → ℝ)
    (hpz : ∀ z, 0 < pz z) (he1 : ∀ z, e z < 1)
    (hr₀ : ∀ z, 0 ≤ r₀ z)
    (h₀ : 0 < ∑ z, pz z * e z * r₀ z) (h₁ : 0 < ∑ z, pz z * e z * r₁ z) :
    miettinen (casePrevalence pz e r₀ r₁) (exposedStandardizedRR pz e r₀ r₁) =
      causalPAF pz e r₀ r₁ := by
  have hB : 0 ≤ ∑ z, pz z * (1 - e z) * r₀ z := by
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (mul_nonneg (le_of_lt (hpz z)) (le_of_lt (sub_pos.mpr (he1 z)))) (hr₀ z)
  have hO : observedRisk pz e r₀ r₁ =
      (∑ z, pz z * e z * r₁ z) + (∑ z, pz z * (1 - e z) * r₀ z) := by
    simp only [observedRisk, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  have hC : (∑ z, pz z * r₀ z) =
      (∑ z, pz z * e z * r₀ z) + (∑ z, pz z * (1 - e z) * r₀ z) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hS : 0 < (∑ z, pz z * e z * r₁ z) + ∑ z, pz z * (1 - e z) * r₀ z :=
    add_pos_of_pos_of_nonneg h₁ hB
  unfold miettinen casePrevalence exposedStandardizedRR causalPAF
  rw [hO, hC]
  field_simp [h₀.ne', h₁.ne', hS.ne']
  ring

end WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted
