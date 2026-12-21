/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MeasureConditionalMutualInformation
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.NormNum

/-! # Tests for measure-theoretic conditional mutual information -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InformationTheory

example : conditionalMutualInformation (0 : Measure (Unit × (Fin 0 × ℝ))) = 0 := by
  let : IsEmpty (Fin 0 × ℝ) := ⟨fun p ↦ Fin.elim0 p.1⟩
  exact conditionalMutualInformation_of_isEmpty _

/-- A probability law supported only at the first of two possible conditioning values. -/
private noncomputable abbrev baseLaw : Measure (Fin 2) := Measure.dirac 0

/-- The constant kernel returning the specified bit. -/
private noncomputable abbrev constantBit (a : Fin 2) : Kernel (Fin 2) (Fin 2) :=
  Kernel.const _ (Measure.dirac a)

example : conditionalMutualInformation (baseLaw ⊗ₘ (constantBit 0 ×ₖ constantBit 1)) = 0 := by
  let κ := constantBit 0 ×ₖ constantBit 1
  let Q := baseLaw ⊗ₘ κ
  change conditionalMutualInformation Q = 0
  have hQ : Q = Q.fst ⊗ₘ κ := by simp only [Q, Measure.fst_compProd]
  calc
    _ = klDiv Q (Q.fst ⊗ₘ κ) := by
      rw [conditionalMutualInformation_eq_klDiv_of_disintegration Q κ hQ]
      simp [κ, Kernel.fst_prod, Kernel.snd_prod]
    _ = 0 := by rw [← hQ, klDiv_self]

private noncomputable abbrev gaussian : Kernel (Fin 2) ℝ := Kernel.const _ (stdGaussian ℝ)

-- Preserve a non-degenerate continuous independence fixture alongside the discrete tests.
example : conditionalMutualInformation (baseLaw ⊗ₘ (gaussian ×ₖ gaussian)) = 0 := by
  let Q := baseLaw ⊗ₘ (gaussian ×ₖ gaussian)
  change conditionalMutualInformation Q = 0
  have hQ : Q = Q.fst ⊗ₘ (gaussian ×ₖ gaussian) := by
    simp only [Q, Measure.fst_compProd]
  calc
    _ = klDiv Q (Q.fst ⊗ₘ (gaussian ×ₖ gaussian)) := by
      rw [conditionalMutualInformation_eq_klDiv_of_disintegration Q (gaussian ×ₖ gaussian) hQ,
        Kernel.fst_prod, Kernel.snd_prod]
    _ = 0 := by rw [← hQ, klDiv_self]

private noncomputable abbrev copiedBit : Measure (Fin 2 × Fin 2) :=
  (1 / 2 : ℝ≥0) • Measure.dirac (0, 0) + (1 / 2 : ℝ≥0) • Measure.dirac (1, 1)

private instance : IsProbabilityMeasure copiedBit where
  measure_univ := by
    have h : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := by norm_num
    have hc := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
    simpa [copiedBit, add_apply, smul_apply, smul_eq_mul] using hc

-- The off-diagonal cylinder has positive reference mass, but no mass under the copied bit law.
example :
    conditionalMutualInformation (Measure.dirac () ⊗ₘ Kernel.const Unit copiedBit) ≠ 0 := by
  let κ := Kernel.const Unit copiedBit
  let Q := Measure.dirac () ⊗ₘ κ
  change conditionalMutualInformation Q ≠ 0
  have hQ : Q = Q.fst ⊗ₘ κ := by simp only [Q, Measure.fst_compProd]
  rw [conditionalMutualInformation_eq_klDiv_of_disintegration Q κ hQ, ne_eq, klDiv_eq_zero_iff]
  intro heq
  let S : Set (Fin 2) := {0}
  let T : Set (Fin 2) := {1}
  have hS : MeasurableSet S := measurableSet_singleton 0
  have hT : MeasurableSet T := measurableSet_singleton 1
  have e := congrArg (fun μ : Measure (Unit × (Fin 2 × Fin 2)) =>
    μ ((Set.univ : Set Unit) ×ˢ (S ×ˢ T))) heq
  simp only [Q, Measure.fst_compProd] at e
  rw [Measure.compProd_apply_prod MeasurableSet.univ (hS.prod hT),
    Measure.compProd_apply_prod MeasurableSet.univ (hS.prod hT)] at e
  simp only [setLIntegral_univ, lintegral_dirac, Kernel.prod_apply_prod,
    Kernel.fst_apply, Kernel.snd_apply, κ, Kernel.const_apply,
    Measure.map_apply measurable_fst hS, Measure.map_apply measurable_snd hT] at e
  norm_num [copiedBit, S, T, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply, Set.indicator] at e

/-- The kernel returning its input bit, so it differs from `constantBit 0` at `1`. -/
private noncomputable abbrev identityBit : Kernel (Fin 2) (Fin 2) :=
  Kernel.deterministic id measurable_id

example :
    baseLaw ⊗ₘ (constantBit 0 ×ₖ constantBit 1) =
      baseLaw ⊗ₘ (identityBit ×ₖ constantBit 1) := by
  apply compProd_prod_congr
  · have hz : ∀ᵐ z ∂baseLaw, z = (0 : Fin 2) := by
      rw [ae_iff]
      simp [baseLaw]
    filter_upwards [hz] with z hz
    simp only [hz, Kernel.const_apply, Kernel.deterministic_apply, id_eq]
  · exact Filter.EventuallyEq.rfl

example (Q : Measure (Unit × (Fin 2 × Fin 2))) [IsFiniteMeasure Q] :
    conditionalMutualInformation ((2 : ℝ≥0) • Q) =
      2 * conditionalMutualInformation Q := by
  rw [conditionalMutualInformation_smul]
  norm_num

end InformationTheory
