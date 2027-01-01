/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.ExpressionMediatedHeritability
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory StatisticalGenetics.ExpressionMediation
open scoped ENNReal

namespace ExpressionMediationTest

-- Uniform outcomes of two independent signs: one standardized genotype and one gene effect.
private noncomputable def μ : Measure (Fin 4) := (4⁻¹ : ℝ≥0∞) • Measure.count

private instance : IsProbabilityMeasure μ :=
  ⟨by simpa [μ] using ENNReal.inv_mul_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)⟩

private lemma average (f : Fin 4 → ℝ) : (∫ ω, f ω ∂μ) = (f 0 + f 1 + f 2 + f 3) / 4 := by
  simp only [μ, integral_smul_measure, integral_count, Fin.sum_univ_four]
  norm_num
  ring

private def genotype (_ : Unit) (ω : Fin 4) : ℝ := if ω.val < 2 then 1 else -1

private def geneEffect (ω : Fin 4) : ℝ := if ω.val % 2 = 0 then 1 else -1

-- Both genes mediate the *same* sign through one marker. Each squared gene effect has mean 1,
-- and the cis-heritability of each gene is 1, but the cross term survives: 4, not 2.
example : causalMediatedHeritability μ (Finset.univ : Finset (Fin 2)) genotype
      (fun _ _ _ => 1) (fun _ => geneEffect) = 4 ∧
    (∫ ω, geneEffect ω ^ 2 ∂μ) = 1 ∧
    meanCisHeritability (S := Unit) μ (Finset.univ : Finset (Fin 2)) (fun _ _ _ => 1) = 1 := by
  rw [causalMediatedHeritability, variance_eq_integral (Measurable.of_discrete.aemeasurable)]
  norm_num [meanCisHeritability, cisHeritability, mediatedEffect, average, Fin.sum_univ_two,
    genotype, geneEffect, Fin.isValue]

-- With one constant gene effect and one centered sign, the cross moment really is zero.
-- Both cis effects equal one, and this time the gene-count formula gives the variance: two.
example : causalMediatedHeritability μ (Finset.univ : Finset (Fin 2)) genotype
    (fun _ _ _ => 1) (fun i ω => if i = 0 then 1 else geneEffect ω) = 2 := by
  rw [causalMediatedHeritability, variance_eq_integral (Measurable.of_discrete.aemeasurable)]
  norm_num [mediatedEffect, average, Fin.sum_univ_two, genotype, geneEffect, Fin.isValue]

-- Restricting the same correlated-gene model to a single gene removes the cross term.
example : causalMediatedHeritability μ ({0} : Finset (Fin 2)) genotype
    (fun _ _ _ => 1) (fun _ => geneEffect) = 1 := by
  rw [causalMediatedHeritability, variance_eq_integral (Measurable.of_discrete.aemeasurable)]
  norm_num [mediatedEffect, average, genotype, geneEffect, Fin.isValue]

example : causalNonmediatedHeritability μ genotype (fun _ _ => 3) = 9 := by
  rw [causalNonmediatedHeritability, variance_eq_integral (Measurable.of_discrete.aemeasurable)]
  norm_num [average, genotype, Fin.isValue]

-- Genotype, expression-mediated effect and residual enter the phenotype in different terms.
example : phenotype genotype (fun _ _ => 3) (fun _ (_ : Fin 2) _ => 1)
    (fun _ => geneEffect) (fun _ => 5) 0 = 10 := by
  norm_num [phenotype, mediatedEffect, genotype, geneEffect, Fin.sum_univ_two]

-- The two profiles put their entire weight on different markers. Squaring the profiles gives
-- (4, 0) and (0, 4), of covariance −4 and variance 4 each under uniform marker sampling.
private def causalProfile (j : Fin 2) (_ : Unit) : ℝ := if j = 0 then 2 else 0

private def assayedProfile (j : Fin 2) (_ : Unit) : ℝ := if j = 0 then 0 else 2

private lemma profileAnti : squaredProfileCorrelationMean Finset.univ causalProfile
    assayedProfile = -1 := by
  unfold squaredProfileCorrelationMean CDIS.correlation
  simp_rw [variance_eq_integral Measurable.of_discrete.aemeasurable]
  norm_num [covariance, integral_smul_measure, integral_count, Fin.sum_univ_two, causalProfile,
    assayedProfile]

-- Across individuals the corresponding scores are twice independent signs. Their squared
-- correlation is zero, not the −1 in the marker-profile display.
example : meanSquaredGeneticCorrelation μ (fun j ω => if j = 0 then genotype () ω else geneEffect ω)
      Finset.univ causalProfile assayedProfile = 0 ∧
    squaredProfileCorrelationMean Finset.univ causalProfile assayedProfile = -1 := by
  refine ⟨?_, profileAnti⟩
  norm_num [meanSquaredGeneticCorrelation, CDIS.correlation, covariance, average,
    causalProfile, assayedProfile, Fin.sum_univ_two, genotype, geneEffect, Fin.isValue]

-- A negative Methods factor does not describe an allocation into two nonnegative components.
example : assayedComponentsOfProfiles Finset.univ causalProfile assayedProfile (3 / 8) (1 / 8) =
    (-3 / 8, 7 / 8) := by
  rw [assayedComponentsOfProfiles, profileAnti]
  norm_num [assayedComponents]

example : assayedComponents (1 / 2) (3 / 8) (1 / 8) = (3 / 16, 5 / 16) := by
  norm_num [assayedComponents]

example {S G : Type*} [Fintype S] (B B' : S → G → ℝ) (hm hn : ℝ) :
    assayedComponentsOfProfiles ∅ B B' hm hn = (0, hn + hm) := by
  simp [assayedComponentsOfProfiles, assayedComponents, squaredProfileCorrelationMean]

-- MESC with one SNP and one gene whose cis-eQTL effect is `1`: the conditioning carries no
-- information, the gene effect is a sign (second moment `1`) and there is no non-mediated effect,
-- so the conditional second moment of the total effect is `1 · 1² + 0`.
example :
    μ[fun ω => (mediatedEffect Finset.univ (fun (_ : Unit) (_ : Fin 1) (_ : Fin 4) => (1 : ℝ))
        (fun _ => geneEffect) () ω + (fun (_ : Unit) (_ : Fin 4) => (0 : ℝ)) () ω) ^ 2 |
        MeasurableSpace.comap (fun (_ : Fin 4) (_ : Fin 1) => (1 : ℝ)) MeasurableSpace.pi]
      =ᵐ[μ] fun _ => 1 * (∑ _ : Fin 1, (1 : ℝ) ^ 2) + 0 := by
  have hle : MeasurableSpace.comap (fun (_ : Fin 4) (_ : Fin 1) => (1 : ℝ)) MeasurableSpace.pi ≤
      (inferInstance : MeasurableSpace (Fin 4)) := measurable_const.comap_le
  have hsq : geneEffect ^ 2 = fun _ => (1 : ℝ) := by
    funext ω
    simp only [Pi.pow_apply, geneEffect]
    split <;> norm_num
  refine condExp_sq_mediatedEffect_add (B := fun (_ : Unit) (_ : Fin 1) (_ : Fin 4) => (1 : ℝ))
    (α := fun _ => geneEffect) (γ := fun (_ : Unit) (_ : Fin 4) => (0 : ℝ)) (k := ())
    (fun _ => measurable_const) (fun _ => MemLp.of_discrete) MemLp.of_discrete
    (fun _ => MemLp.of_discrete) (fun i i' h => (h (Subsingleton.elim i i')).elim)
    (fun _ => ?_) (fun _ => ?_) ?_
  · have h0 : geneEffect * (fun _ : Fin 4 => (0 : ℝ)) = 0 := by
      funext ω
      simp only [Pi.mul_apply, mul_zero, Pi.zero_apply]
    change (μ[geneEffect * (fun _ : Fin 4 => (0 : ℝ)) | _] : Fin 4 → ℝ) =ᵐ[μ] 0
    rw [h0, condExp_zero]
  · change (μ[geneEffect ^ 2 | _] : Fin 4 → ℝ) =ᵐ[μ] _
    rw [hsq, condExp_const hle]
  · have h0 : (fun _ : Fin 4 => (0 : ℝ)) ^ 2 = 0 := by
      funext ω
      simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Pi.zero_apply]
    change (μ[(fun _ : Fin 4 => (0 : ℝ)) ^ 2 | _] : Fin 4 → ℝ) =ᵐ[μ] _
    rw [h0, condExp_zero]
    rfl
end ExpressionMediationTest
