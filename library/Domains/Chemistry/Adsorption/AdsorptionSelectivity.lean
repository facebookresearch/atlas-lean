/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.NormNum.Ineq

/-!
# Adsorption selectivity

For a mixture in equilibrium with an adsorbent, compare the molar loading ratio `qᵢ / qⱼ`
with either the bulk partial fugacity ratio `fᵢ / fⱼ` or the bulk mole-fraction ratio `yᵢ / yⱼ`.
The physical interpretation assumes positive loadings and positive bulk data for the two
components. The definition is a total real quotient; in particular Lean's division by zero
is not a prescription for interpreting an absent component.

Selectivity above one means that the loading ratio exceeds the *chosen* bulk ratio. Only
the composition convention directly characterizes relative enrichment. In a binary mixture
this also characterizes an increase in the mole fraction of component `i`; in a larger mixture
it need not. Selectivity can vary with composition and pressure through the equilibrium inputs.
Under a common-capacity competitive Langmuir loading law the fugacity convention instead gives
the constant affinity ratio.

R. Krishna and J. M. van Baten, *ACS Omega* 6 (2021), 15499–15513,
[Eq. (1)](https://doi.org/10.1021/acsomega.1c02136), use `yᵢ = fᵢ / ∑ₖ fₖ`. With positive
fugacities, the common sum cancels, so their fugacity and composition ratios agree. Here the
bulk mole fractions need not be normalized fugacities: under `fₖ = φₖ * yₖ * P`, the fugacity
selectivity is the composition selectivity times `φⱼ / φᵢ` at nonzero pressure.
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.AdsorptionSelectivity

/-- The adsorbed molar loading ratio divided by the bulk ratio. For an equilibrium mixture with
positive `qᵢ`, `qⱼ`, `xᵢ`, `xⱼ`, taking the `x` values to be partial fugacities gives fugacity
selectivity; taking them to be bulk mole fractions gives composition selectivity. The formula
is defined on all reals by totalized division, also outside this physical regime. -/
noncomputable def adsorptionSelectivity (qᵢ qⱼ xᵢ xⱼ : ℝ) : ℝ := (qᵢ / qⱼ) / (xᵢ / xⱼ)

/-- Positive loadings and positive bulk data give strictly positive selectivity. -/
theorem adsorptionSelectivity_pos {qᵢ qⱼ xᵢ xⱼ : ℝ}
    (hqi : 0 < qᵢ) (hqj : 0 < qⱼ) (hxi : 0 < xᵢ) (hxj : 0 < xⱼ) :
    0 < adsorptionSelectivity qᵢ qⱼ xᵢ xⱼ :=
  div_pos (div_pos hqi hqj) (div_pos hxi hxj)

/-- Comparing a component with itself gives one for any nonzero real loading and bulk datum. -/
theorem adsorptionSelectivity_self {q x : ℝ} (hq : q ≠ 0) (hx : x ≠ 0) :
    adsorptionSelectivity q q x x = 1 := by
  simp [adsorptionSelectivity, div_self hq, div_self hx]

/-- Interchanging the components inverts selectivity, even for the total quotient on all reals. -/
theorem adsorptionSelectivity_reciprocal (qᵢ qⱼ xᵢ xⱼ : ℝ) :
    adsorptionSelectivity qⱼ qᵢ xⱼ xᵢ = (adsorptionSelectivity qᵢ qⱼ xᵢ xⱼ)⁻¹ := by
  rw [adsorptionSelectivity, adsorptionSelectivity, ← inv_div qᵢ qⱼ, ← inv_div xᵢ xⱼ,
    inv_div_inv, inv_div]

/-- Pairwise selectivities multiply through an intermediate component with nonzero loading and
bulk datum. Neither endpoint needs to be nonzero for the total real identity. -/
theorem adsorptionSelectivity_chain (qᵢ qⱼ qₖ xᵢ xⱼ xₖ : ℝ) (hqj : qⱼ ≠ 0) (hxj : xⱼ ≠ 0) :
    adsorptionSelectivity qᵢ qⱼ xᵢ xⱼ * adsorptionSelectivity qⱼ qₖ xⱼ xₖ =
      adsorptionSelectivity qᵢ qₖ xᵢ xₖ := by
  simp only [adsorptionSelectivity, div_mul_div_comm, div_mul_div_cancel₀ hqj,
    div_mul_div_cancel₀ hxj]

/-- For nonzero real loadings, using fugacities or mole fractions gives the same selectivity
exactly when the two bulk ratios agree. No sign assumptions are needed for the algebra. -/
theorem adsorptionSelectivity_eq_iff_bulk_ratio_eq {qᵢ qⱼ : ℝ} (hqi : qᵢ ≠ 0) (hqj : qⱼ ≠ 0)
    (fᵢ fⱼ yᵢ yⱼ : ℝ) :
    adsorptionSelectivity qᵢ qⱼ fᵢ fⱼ = adsorptionSelectivity qᵢ qⱼ yᵢ yⱼ ↔
      fᵢ / fⱼ = yᵢ / yⱼ := by
  change (qᵢ / qⱼ) * (fᵢ / fⱼ)⁻¹ = (qᵢ / qⱼ) * (yᵢ / yⱼ)⁻¹ ↔ _
  exact ⟨fun h => inv_inj.mp (mul_left_cancel₀ (div_ne_zero hqi hqj) h),
    fun h => by rw [h]⟩

/-- If each fugacity is its coefficient times its mole fraction times the same nonzero pressure,
fugacity selectivity is composition selectivity times `φⱼ / φᵢ`. Only the common pressure must
be nonzero for this real identity; physically the coefficients and mole fractions are positive. -/
theorem adsorptionSelectivity_fugacity_correction {qᵢ qⱼ fᵢ fⱼ yᵢ yⱼ φᵢ φⱼ P : ℝ}
    (hP : P ≠ 0) (hfi : fᵢ = φᵢ * yᵢ * P) (hfj : fⱼ = φⱼ * yⱼ * P) :
    adsorptionSelectivity qᵢ qⱼ fᵢ fⱼ = adsorptionSelectivity qᵢ qⱼ yᵢ yⱼ * (φⱼ / φᵢ) := by
  rw [adsorptionSelectivity, adsorptionSelectivity, hfi, hfj, mul_div_mul_right _ _ hP,
    mul_div_mul_comm, mul_comm (φᵢ / φⱼ), div_mul_eq_div_div, div_eq_mul_inv _ (φᵢ / φⱼ), inv_div]

/-- If `fᵢ = φ * yᵢ * P` and `fⱼ = φ * yⱼ * P` with the same `φ ≠ 0` and `P ≠ 0`, the two
selectivities agree for all real loadings and mole fractions: the common factor `φ * P`
cancels from the bulk ratio. The ideal gas is the special case `φ = 1`. -/
theorem adsorptionSelectivity_equal_coefficients {qᵢ qⱼ fᵢ fⱼ yᵢ yⱼ φ P : ℝ}
    (hφ : φ ≠ 0) (hP : P ≠ 0) (hfi : fᵢ = φ * yᵢ * P) (hfj : fⱼ = φ * yⱼ * P) :
    adsorptionSelectivity qᵢ qⱼ fᵢ fⱼ = adsorptionSelectivity qᵢ qⱼ yᵢ yⱼ := by
  rw [adsorptionSelectivity_fugacity_correction hP hfi hfj, div_self hφ, mul_one]

/-- Dividing both loadings by the same nonzero total loading leaves selectivity unchanged,
for arbitrary real pair loadings and bulk data. In a mixture this replaces loadings with
adsorbed-phase mole fractions. -/
theorem adsorptionSelectivity_of_adsorbed_fractions (qᵢ qⱼ yᵢ yⱼ : ℝ) {qTot : ℝ}
    (hTot : qTot ≠ 0) :
    adsorptionSelectivity (qᵢ / qTot) (qⱼ / qTot) yᵢ yⱼ = adsorptionSelectivity qᵢ qⱼ yᵢ yⱼ := by
  simp only [adsorptionSelectivity, div_div_div_cancel_right₀ hTot]

/-- For positive bulk data and arbitrary real loadings, selectivity exceeds one exactly when the
loading ratio exceeds the bulk ratio. For positive equilibrium loadings `qᵢ > 0` and `qⱼ > 0`,
using bulk mole fractions makes this a criterion for relative enrichment of `i` over `j`.
Using fugacities compares only with the fugacity ratio. -/
theorem one_lt_adsorptionSelectivity_iff (qᵢ qⱼ : ℝ) {xᵢ xⱼ : ℝ} (hxi : 0 < xᵢ) (hxj : 0 < xⱼ) :
    1 < adsorptionSelectivity qᵢ qⱼ xᵢ xⱼ ↔ xᵢ / xⱼ < qᵢ / qⱼ :=
  one_lt_div (div_pos hxi hxj)

/-- In a binary mixture with positive loadings and positive bulk mole fractions summing to one,
composition selectivity exceeds one exactly when `i` has a larger adsorbed than bulk fraction. -/
theorem one_lt_adsorptionSelectivity_binary_iff {qᵢ qⱼ yᵢ yⱼ : ℝ} (hqi : 0 < qᵢ) (hqj : 0 < qⱼ)
    (hyi : 0 < yᵢ) (hyj : 0 < yⱼ) (hsum : yᵢ + yⱼ = 1) :
    1 < adsorptionSelectivity qᵢ qⱼ yᵢ yⱼ ↔ yᵢ < qᵢ / (qᵢ + qⱼ) := by
  rw [one_lt_adsorptionSelectivity_iff _ _ hyi hyj, div_lt_div_iff₀ hyj hqj,
    lt_div_iff₀ (add_pos hqi hqj)]
  calc
    yᵢ * qⱼ < qᵢ * yⱼ ↔ qᵢ * yᵢ + yᵢ * qⱼ < qᵢ * yᵢ + qᵢ * yⱼ := (add_lt_add_iff_left _).symm
    _ ↔ _ := by rw [← mul_add, hsum, mul_one, mul_add, mul_comm yᵢ qᵢ]

/-- Under exact Henry laws `qᵢ = Kᵢ * fᵢ` and `qⱼ = Kⱼ * fⱼ` at nonzero fugacities,
fugacity selectivity equals `Kᵢ / Kⱼ`. The real identity does not require positive constants;
it concerns the linear model, not a limit theorem for arbitrary isotherms. -/
theorem adsorptionSelectivity_henry {qᵢ qⱼ Kᵢ Kⱼ fᵢ fⱼ : ℝ} (hfi : fᵢ ≠ 0) (hfj : fⱼ ≠ 0)
    (hqi : qᵢ = Kᵢ * fᵢ) (hqj : qⱼ = Kⱼ * fⱼ) : adsorptionSelectivity qᵢ qⱼ fᵢ fⱼ = Kᵢ / Kⱼ := by
  rw [adsorptionSelectivity, hqi, hqj, mul_div_mul_comm,
    mul_div_cancel_right₀ _ (div_ne_zero hfi hfj)]

/-- For competitive Langmuir loadings `M * (bᵢ * fᵢ) / D` and `M * (bⱼ * fⱼ) / D`,
fugacity selectivity is the affinity ratio `bᵢ / bⱼ`, independent of the mixture and pressure.
The common capacity, common denominator and both fugacities must be nonzero. Physically
`D = 1 + ∑ₖ bₖ fₖ` and all these quantities and affinities are positive. -/
theorem adsorptionSelectivity_competitive_langmuir {qᵢ qⱼ bᵢ bⱼ fᵢ fⱼ M D : ℝ}
    (hM : M ≠ 0) (hD : D ≠ 0) (hfi : fᵢ ≠ 0) (hfj : fⱼ ≠ 0)
    (hqi : qᵢ = M * (bᵢ * fᵢ) / D) (hqj : qⱼ = M * (bⱼ * fⱼ) / D) :
    adsorptionSelectivity qᵢ qⱼ fᵢ fⱼ = bᵢ / bⱼ := by
  rw [adsorptionSelectivity, hqi, hqj, div_div_div_cancel_right₀ hD, mul_div_mul_left _ _ hM]
  exact adsorptionSelectivity_henry hfi hfj rfl rfl

/-- In an equimolar binary bulk with fugacity ratio `1/2` and loading ratio `2/3`, fugacity
selectivity is `4/3` but composition selectivity is `2/3`. Thus the former can exceed one
without relative enrichment in composition. -/
theorem fugacity_selectivity_without_composition_enrichment :
    adsorptionSelectivity 2 3 1 2 = 4 / 3 ∧ adsorptionSelectivity 2 3 (1 / 2) (1 / 2) = 2 / 3 := by
  norm_num [adsorptionSelectivity]

/-- For ternary bulk fractions `(0.1, 0.1, 0.8)` and loadings `(0.2, 0.1, 10)`, the first
component has selectivity two over the second, but its adsorbed mole fraction is below `0.1`.
The third component enters the total loading, not the pairwise selectivity. -/
theorem ternary_relative_enrichment_without_absolute_enrichment :
    (1 / 10 : ℝ) + 1 / 10 + 4 / 5 = 1 ∧
      adsorptionSelectivity (1 / 5) (1 / 10) (1 / 10) (1 / 10) = 2 ∧
      (1 / 5 : ℝ) / (1 / 5 + 1 / 10 + 10) < 1 / 10 := by
  norm_num [adsorptionSelectivity]

end Domains.Chemistry.Adsorption.AdsorptionSelectivity
