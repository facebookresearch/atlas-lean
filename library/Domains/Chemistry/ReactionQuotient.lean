/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Thermodynamics.RelativeActivityPotential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Reaction quotient and equilibrium constant

Defines the reaction quotient, reaction equilibrium, and thermodynamic equilibrium constant.
The specification proves the weighted logarithm formula, equilibrium electrical correction,
scaling and standard-state identities, and the ion-transfer ratio and its injectivity.

Source: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., Chemistry LibreTexts edition,
§11.8.1, Eqs. (11.8.3)–(11.8.11), for the quotient, its logarithm, the equilibrium condition
and the exponential formula for the constant; the source does not state the scaling,
change-of-standard-state and potential-difference clauses, which are stated here without a
source:
https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/11%3A_Reactions_and_Other_Chemical_Processes/11.08%3A_The_Thermodynamic_Equilibrium_Constant
-/

@[expose] public section

namespace WantedExt.Chemistry

open Domains.Chemistry.Thermodynamics.RelativeActivityPotential

/-- The dimensionless reaction quotient `Q = ∏ i, a_i ^ ν_i` of the activities `a` for a finite set
of species with stoichiometric numbers `ν` (positive for products, negative for reactants). The
definition takes any real activities; physical activities are positive, relative to chosen
standard states. -/
noncomputable def reactionQuotient {ι : Type*} [Fintype ι] (ν a : ι → ℝ) : ℝ :=
  ∏ i, (a i) ^ (ν i)

/-- Equilibrium with respect to the reaction: `∑ i, ν_i μ_i = 0` for the molar electrochemical
potentials `μ`. This does not assert equilibrium with respect to every other possible process. -/
def IsReactionEquilibrium {ι : Type*} [Fintype ι] (ν μ : ι → ℝ) : Prop :=
  ∑ i, ν i * μ i = 0

/-- The thermodynamic equilibrium constant `K = exp(-(∑ i, ν_i μ₀_i) / (R T))` at temperature `T`
for the reaction and chosen standard chemical potentials `μ₀`. The definition takes any real
`R` and `T`. At reaction equilibrium, its identification with the reaction quotient is
guaranteed when charge is conserved and all participating charged species share one electric
potential (`reactionQuotient_spec`). -/
noncomputable def thermodynamicEquilibriumConstant {ι : Type*} [Fintype ι]
    (ν μ₀ : ι → ℝ) (R T : ℝ) : ℝ :=
  Real.exp (-(∑ i, ν i * μ₀ i) / (R * T))

private theorem quotient_pos {ι : Type*} [Fintype ι] (ν a : ι → ℝ)
    (ha : ∀ i, 0 < a i) : 0 < reactionQuotient ν a := by
  exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ha i) _

private theorem quotient_log {ι : Type*} [Fintype ι] (ν a : ι → ℝ)
    (ha : ∀ i, 0 < a i) :
    Real.log (reactionQuotient ν a) = ∑ i, ν i * Real.log (a i) := by
  unfold reactionQuotient
  rw [Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (ha i) _).ne']
  simp_rw [Real.log_rpow (ha _)]

private theorem quotient_relative {ι : Type*} [Fintype ι] (ν μ μ₀ φ : ι → ℝ)
    (z : ι → ℤ) (R T F : ℝ) :
    reactionQuotient ν (fun i ↦ relativeActivity (μ i) (μ₀ i) R T F (z i) (φ i)) =
      Real.exp (((∑ i, ν i * μ i) - (∑ i, ν i * μ₀ i) -
        F * ∑ i, ν i * (z i : ℝ) * φ i) / (R * T)) := by
  rw [← Real.exp_log (quotient_pos ν _ fun i ↦ relativeActivity_pos ..),
    quotient_log ν _ (fun i ↦ relativeActivity_pos ..)]
  simp only [relativeActivity, Real.log_exp]
  congr 1
  simp_rw [mul_div, mul_sub]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Reaction quotient and thermodynamic equilibrium constant for finitely many species,
with real stoichiometric numbers, positive dimensionless relative activities, and positive
`R`, `T` and `F`.

The quotient is the product of activities to their stoichiometric powers, and its logarithm
is the stoichiometric sum of their logarithms. Activities may depend on temperature,
pressure, composition and reaction progress; the statement compares given activity vectors.
Equal participating activities give equal quotients; a change in their weighted logarithmic sum
changes the quotient.

At reaction equilibrium, charge conservation and a common electric potential for all
participating charged species are sufficient to identify the quotient with
`thermodynamicEquilibriumConstant`.
The electrical correction displayed without these conditions explains the dependence on
potential difference for transfer of an ion. In the transfer clause, for an ion of nonzero
charge number `z` with the same electrochemical and standard chemical potentials in two phases
at electric potentials `φ₁` and `φ₂`, the activity ratio is `exp(-z F (φ₂ - φ₁) / (R T))`, an
injective function of the potential difference.

Scaling the reaction by a positive real number raises both the quotient and constant to
that power. Changing standard states multiplies both by the displayed factor; the constant
and any compared standard reaction potential must use the same `μ₀`. Here `μ₀` is prescribed
at the given temperature, so the electrical cancellation leaves no composition, pressure,
or phase-potential parameter in the constant.

Source: H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., Chemistry LibreTexts edition,
§11.8.1, Eqs. (11.8.3)–(11.8.11), for the quotient, its logarithm, the equilibrium condition
and the exponential formula for the constant; the source does not state the scaling,
change-of-standard-state and potential-difference clauses, which are stated here without a
source:
https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/11%3A_Reactions_and_Other_Chemical_Processes/11.08%3A_The_Thermodynamic_Equilibrium_Constant
-/
public theorem reactionQuotient_spec {ι : Type*} [Fintype ι]
    (ν μ₀ : ι → ℝ) (z : ι → ℤ) (R T F : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) :
    (∀ (a : ι → ℝ), (∀ i, 0 < a i) →
      0 < reactionQuotient ν a ∧
      Real.log (reactionQuotient ν a) = ∑ i, ν i * Real.log (a i) ∧
      (∀ (b : ι → ℝ), (∀ i, 0 < b i) →
        (reactionQuotient ν b = reactionQuotient ν a ↔
          ∑ i, ν i * Real.log (b i) = ∑ i, ν i * Real.log (a i))) ∧
      (∀ (b : ι → ℝ), (∀ i, ν i ≠ 0 → b i = a i) →
        reactionQuotient ν b = reactionQuotient ν a) ∧
      (∀ (c : ℝ), 0 < c →
        reactionQuotient (fun i ↦ c * ν i) a = (reactionQuotient ν a) ^ c)) ∧
    (∀ (μ φ : ι → ℝ),
      let a := fun i ↦ relativeActivity (μ i) (μ₀ i) R T F (z i) (φ i)
      IsReactionEquilibrium ν μ →
        reactionQuotient ν a = thermodynamicEquilibriumConstant ν μ₀ R T *
          Real.exp (-(F * ∑ i, ν i * (z i : ℝ) * φ i) / (R * T)) ∧
        ((∑ i, ν i * (z i : ℝ) = 0) →
          (∃ φ₀ : ℝ, ∀ i, ν i ≠ 0 → z i ≠ 0 → φ i = φ₀) →
          thermodynamicEquilibriumConstant ν μ₀ R T = reactionQuotient ν a)) ∧
    (∀ (c : ℝ), 0 < c →
      thermodynamicEquilibriumConstant (fun i ↦ c * ν i) μ₀ R T =
        (thermodynamicEquilibriumConstant ν μ₀ R T) ^ c) ∧
    (∀ (μ₀' : ι → ℝ),
      thermodynamicEquilibriumConstant ν μ₀' R T =
        thermodynamicEquilibriumConstant ν μ₀ R T *
          Real.exp ((∑ i, ν i * (μ₀ i - μ₀' i)) / (R * T))) ∧
    (∀ (μ φ μ₀' : ι → ℝ),
      reactionQuotient ν (fun i ↦ relativeActivity (μ i) (μ₀' i) R T F (z i) (φ i)) =
        reactionQuotient ν (fun i ↦ relativeActivity (μ i) (μ₀ i) R T F (z i) (φ i)) *
          Real.exp ((∑ i, ν i * (μ₀ i - μ₀' i)) / (R * T))) ∧
    (∀ (zIon : ℤ), zIon ≠ 0 → ∀ (μIon μStd φ₁ φ₂ : ℝ),
      relativeActivity μIon μStd R T F zIon φ₂ /
          relativeActivity μIon μStd R T F zIon φ₁ =
        Real.exp (-((zIon : ℝ) * F * (φ₂ - φ₁)) / (R * T)) ∧
      Function.Injective (fun δ : ℝ ↦ Real.exp (-((zIon : ℝ) * F * δ) / (R * T))))
    := by
  have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨quotient_pos ν a ha, quotient_log ν a ha, ?_, ?_, ?_⟩
    · intro b hb
      rw [← quotient_log ν b hb, ← quotient_log ν a ha]
      exact (Real.log_injOn_pos.eq_iff (quotient_pos ν b hb) (quotient_pos ν a ha)).symm
    · intro b hb
      unfold reactionQuotient
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : ν i = 0
      · simp [hi]
      · rw [hb i hi]
    · intro c _hc
      apply Real.log_injOn_pos (quotient_pos _ a ha)
        (Real.rpow_pos_of_pos (quotient_pos ν a ha) c)
      rw [quotient_log _ a ha, Real.log_rpow (quotient_pos ν a ha), quotient_log ν a ha,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  · intro μ φ a hμ
    have hformula : reactionQuotient ν a = thermodynamicEquilibriumConstant ν μ₀ R T *
        Real.exp (-(F * ∑ i, ν i * (z i : ℝ) * φ i) / (R * T)) := by
      dsimp [a]
      rw [quotient_relative, hμ, thermodynamicEquilibriumConstant, ← Real.exp_add]
      congr 1
      ring
    refine ⟨hformula, ?_⟩
    intro hz ⟨φ₀, hφ⟩
    have helectric : (∑ i, ν i * (z i : ℝ) * φ i) = 0 := by
      calc
        (∑ i, ν i * (z i : ℝ) * φ i) = ∑ i, ν i * (z i : ℝ) * φ₀ := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hν : ν i = 0
          · simp [hν]
          · by_cases hzi : z i = 0
            · simp [hzi]
            · rw [hφ i hν hzi]
        _ = (∑ i, ν i * (z i : ℝ)) * φ₀ := (Finset.sum_mul ..).symm
        _ = 0 := by rw [hz, zero_mul]
    simpa only [helectric, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one] using
      hformula.symm
  · intro c _hc
    unfold thermodynamicEquilibriumConstant
    rw [← Real.exp_mul]
    congr 1
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  · intro μ₀'
    unfold thermodynamicEquilibriumConstant
    rw [← Real.exp_add]
    congr 1
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  · intro μ φ μ₀'
    rw [quotient_relative, quotient_relative, ← Real.exp_add]
    congr 1
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  · intro zIon hz μIon μStd φ₁ φ₂
    refine ⟨?_, ?_⟩
    · unfold relativeActivity
      rw [← Real.exp_sub]
      congr 1
      ring
    · intro δ₁ δ₂ hδ
      have heq := Real.exp_injective hδ
      have hzF : (zIon : ℝ) * F ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hz) hF.ne'
      exact mul_left_cancel₀ hzF (neg_injective ((div_left_inj₀ hRT).mp heq))

end WantedExt.Chemistry
