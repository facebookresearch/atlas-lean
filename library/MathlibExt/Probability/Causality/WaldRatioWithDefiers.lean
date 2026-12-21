/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.WaldRatioWithDefiersModel
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum

/-!
# The Wald ratio can differ from the complier effect without monotonicity

The fair instrument is independent of the three strata, with complier mass `1/2` and defier
and never-taker masses `1/4` each. With zero untreated outcomes and treated outcomes `1`, `-1`
and `0`, the model satisfies independence, exclusion, integrability and positivity of both arms,
but violates monotonicity. Its first stage is `1/4` and its reduced form is `3/4`, so its Wald
ratio is `3` even though its complier effect is `1`.

## References

* ATLAS, "A defier model in which the Wald ratio is not the complier effect",
  the three-stratum example.
* Josh Angrist and Iván Fernández-Val, "ExtrapoLATE-ing: External Validity and
  Overidentification in the LATE Framework" (May 2011), PDF p. 4, "LATE Theorem: Imbens and
  Angrist (1994)" (monotone background only).
  https://www.cedlas.econo.unlp.edu.ar/wp/wp-content/uploads/Angrist3.pdf#page=4
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MathlibExt.Biology.StatisticalGenetics.MendelianRandomization.PotentialOutcomes

private theorem defier_arm_means :
    defierModel.armMean defierLaw defierModel.treated true = 1 / 2 ∧
    defierModel.armMean defierLaw defierModel.treated false = 1 / 4 ∧
    defierModel.armMean defierLaw defierModel.observedOutcome true = 1 / 2 ∧
    defierModel.armMean defierLaw defierModel.observedOutcome false = -(1 / 4) := by
  simp only [defierModel_armMean, (defierModel_observed _ _).1, (defierModel_observed _ _).2]
  norm_num

private theorem defier_complier_effect (z : Bool) :
    (∫ ω, defierModel.outcome z true ω - defierModel.outcome z false ω
      ∂defierLaw[|defierModel.compliers]) = 1 := by
  have hC : defierLaw defierModel.compliers ≠ 0 := by
    rw [defierModel_compliers, defierLaw_stratum]
    norm_num
  have := cond_isProbabilityMeasure hC
  calc
    _ = ∫ _ : Bool × Fin 3, (1 : ℝ) ∂defierLaw[|defierModel.compliers] := by
      simp only [ProbabilityTheory.cond, integral_smul_measure]
      congr 1
      apply setIntegral_congr_fun MeasurableSet.of_discrete
      rintro ⟨a, i⟩ hi
      rw [defierModel_compliers] at hi
      have hi0 : i = 0 := hi.2
      subst i
      simp only [(defierModel_potentials a z true 0).2, (defierModel_potentials a z false 0).2]
      norm_num
    _ = 1 := by simp

/-- **Wald ratio with defiers.** The finite product probability model `defierModel` under
`defierLaw` has fair instrument arms and stratum masses `1/2`, `1/4`, `1/4` (compliers,
defiers, never-takers). Its joint potential variables are independent of the instrument, its
potential outcomes are integrable, and exclusion holds, but monotonicity fails. Its first
stage (treated rate in arm `1` minus arm `0`) is `1/4` and its reduced form (outcome mean in
arm `1` minus arm `0`) is `3/4`. Its Wald estimand is `3`, while the mean of
`Y(z, 1) - Y(z, 0)` under the conditional law on the compliers is `1` for either `z`.
This is the three-stratum example in ATLAS, "A defier model in which the Wald ratio is not
the complier effect". -/
theorem wald_ratio_with_defiers :
    (∀ z, defierLaw (defierModel.instrument ⁻¹' {z}) = ↑(1 / 2 : ℝ≥0)) ∧
    (∀ i : Fin 3,
      defierLaw ((univ : Set Bool) ×ˢ {i}) = ↑(if i = 0 then (1 / 2 : ℝ≥0) else 1 / 4)) ∧
    defierModel.Independence defierLaw ∧ defierModel.Exclusion ∧
    (∀ z d, Integrable (defierModel.outcome z d) defierLaw) ∧ ¬ defierModel.Monotonicity ∧
    defierModel.armMean defierLaw defierModel.treated true -
      defierModel.armMean defierLaw defierModel.treated false = 1 / 4 ∧
    defierModel.armMean defierLaw defierModel.observedOutcome true -
      defierModel.armMean defierLaw defierModel.observedOutcome false = 3 / 4 ∧
    defierModel.waldEstimand defierLaw = 3 ∧
    ∀ z, (∫ ω, defierModel.outcome z true ω - defierModel.outcome z false ω
      ∂defierLaw[|defierModel.compliers]) = 1 := by
  obtain ⟨hD1, hD0, hY1, hY0⟩ := defier_arm_means
  refine ⟨defierLaw_arm, defierLaw_stratum, defierModel_independence, ?_,
    (fun _ _ => Integrable.of_finite), ?_, ?_, ?_, ?_, defier_complier_effect⟩
  · intro d ⟨a, i⟩
    rw [(defierModel_potentials a false d i).2, (defierModel_potentials a true d i).2]
  · intro h
    have h₁ := h (false, 1)
    rw [(defierModel_potentials false false false 1).1,
      (defierModel_potentials false true false 1).1] at h₁
    exact (by decide : ¬ true ≤ false) h₁
  · rw [hD1, hD0]
    norm_num
  · rw [hY1, hY0]
    norm_num
  · rw [waldEstimand, hD1, hD0, hY1, hY0]
    norm_num

end MathlibExt.Biology.StatisticalGenetics.MendelianRandomization.PotentialOutcomes
