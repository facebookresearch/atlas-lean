/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ExpressionProgramHDPSharedAtoms

/-!
# Tests for the shared atoms of the expression program hierarchy

`IsExpressionProgramHDP.ae_sharedAtoms` is applied to a general model, to a program base without
atoms and to a program base that is a point mass.

* Almost surely a program is null for a group or a sample exactly when it is null for the corpus.
* If the base has no atoms, almost surely the corpus, all groups and all samples are singular to it.
* If the base is a point mass, almost surely all these measures give that point mass one.
-/

open MeasureTheory ProbabilityTheory Set Domains.Biology.Omics

namespace DomainsTest.Biology.Omics.ExpressionProgramHDPSharedAtoms

universe u

variable {Ω : Type*} {Θ L X : Type u} [MeasurableSpace Ω] [MeasurableSpace Θ]
  [StandardBorelSpace Θ] [MeasurableSpace L] [MeasurableSpace X] {D : ℕ} {P : Measure Ω}
  {n : Fin D → ℕ} {γ α₀ α₁ δ : ℝ} {hγ : 0 < γ} {h₀ : 0 < α₀} {h₁ : 0 < α₁} {hδ : 0 < δ}
  {B : Measure L} [IsProbabilityMeasure B] {emit : Kernel Θ X} [IsMarkovKernel emit]
  {corpus : Ω → Measure Θ} [∀ ω, IsProbabilityMeasure (corpus ω)]
  {prior : Ω → Measure L} [∀ ω, IsProbabilityMeasure (prior ω)] {label : Ω → Fin D → L}
  {groups : Ω → ℕ → Measure Θ} [∀ ω g, IsProbabilityMeasure (groups ω g)]
  {samples : Ω → Fin D → Measure Θ} [∀ ω d, IsProbabilityMeasure (samples ω d)]
  {program : Ω → (Σ d, Fin (n d)) → Θ} {obs : Ω → (Σ d, Fin (n d)) → X}

-- The groups and the samples have the atoms of the corpus.
example {H : Measure Θ} [IsProbabilityMeasure H]
    (h : IsExpressionProgramHDP P n γ α₀ α₁ δ hγ h₀ h₁ hδ H B emit corpus prior label
      groups samples program obs) :
    ∀ᵐ ω ∂P, ∀ θ, (∀ g, groups ω g {θ} = 0 ↔ corpus ω {θ} = 0) ∧
      ∀ d, samples ω d {θ} = 0 ↔ corpus ω {θ} = 0 := by
  filter_upwards [h.ae_sharedAtoms] with ω ⟨S, _, hc, hg, hs⟩ θ
  by_cases hθ : θ ∈ S
  · exact ⟨fun g ↦ iff_of_false ((hg g).2 θ hθ).ne' (hc.2 θ hθ).ne',
      fun d ↦ iff_of_false ((hs d).2 θ hθ).ne' (hc.2 θ hθ).ne'⟩
  · have hsub : {θ} ⊆ Sᶜ := singleton_subset_iff.2 hθ
    exact ⟨fun g ↦ iff_of_true (measure_mono_null hsub (hg g).1) (measure_mono_null hsub hc.1),
      fun d ↦ iff_of_true (measure_mono_null hsub (hs d).1) (measure_mono_null hsub hc.1)⟩

-- For a base without atoms, the corpus, the groups and the samples are singular to the base.
example {H : Measure Θ} [IsProbabilityMeasure H] [NullSingletonClass H]
    (h : IsExpressionProgramHDP P n γ α₀ α₁ δ hγ h₀ h₁ hδ H B emit corpus prior label
      groups samples program obs) :
    ∀ᵐ ω ∂P, corpus ω ⟂ₘ H ∧ (∀ g, groups ω g ⟂ₘ H) ∧ ∀ d, samples ω d ⟂ₘ H := by
  filter_upwards [h.ae_sharedAtoms] with ω ⟨S, hS, hc, hg, hs⟩
  have key {ν : Measure Θ} (hν : ν Sᶜ = 0) : ν ⟂ₘ H :=
    ⟨Sᶜ, hS.measurableSet.compl, hν, by rw [compl_compl]; exact hS.measure_zero H⟩
  exact ⟨key hc.1, fun g ↦ key (hg g).1, fun d ↦ key (hs d).1⟩

-- For a point mass as base, all the mass of the corpus, the groups and the samples is there.
example {θ₀ : Θ}
    (h : IsExpressionProgramHDP P n γ α₀ α₁ δ hγ h₀ h₁ hδ (Measure.dirac θ₀) B emit corpus prior
      label groups samples program obs) :
    ∀ᵐ ω ∂P, corpus ω {θ₀} = 1 ∧ (∀ g, groups ω g {θ₀} = 1) ∧ ∀ d, samples ω d {θ₀} = 1 := by
  have hm : MeasurableSet {θ₀}ᶜ := (measurableSet_singleton θ₀).compl
  have hlaw : HasLaw corpus (dirichletProcess γ hγ (Measure.dirac θ₀)) P :=
    measurePreserving_fst.hasLaw.comp h.2.2.1
  have hbase : ∀ᵐ ω ∂P, corpus ω {θ₀}ᶜ = 0 := by
    have hmean := lintegral_dirichletProcess_apply γ hγ (Measure.dirac θ₀) hm
    rw [Measure.dirac_apply' _ hm, indicator_of_notMem (by simp),
      lintegral_eq_zero_iff (Measure.measurable_coe hm), ← hlaw.map_eq] at hmean
    exact ae_of_ae_map hlaw.aemeasurable hmean
  filter_upwards [h.ae_sharedAtoms, hbase] with ω ⟨S, _, hc, hg, hs⟩ h0
  have hS : {θ₀}ᶜ ⊆ Sᶜ := fun θ hθ hθS ↦
    (hc.2 θ hθS).ne' (measure_mono_null (singleton_subset_iff.2 hθ) h0)
  have key {ν : Measure Θ} [IsProbabilityMeasure ν] (hν : ν Sᶜ = 0) : ν {θ₀} = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton θ₀)).1 (measure_mono_null hS hν)
  exact ⟨key hc.1, fun g ↦ key (hg g).1, fun d ↦ key (hs d).1⟩

end DomainsTest.Biology.Omics.ExpressionProgramHDPSharedAtoms
