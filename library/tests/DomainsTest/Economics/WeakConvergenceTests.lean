/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.WeakConvergenceTests
import Mathlib.Probability.Kernel.Basic

/-!
# Tests for tests under a weak convergence assumption
-/

namespace DomainsTest.Economics.WeakConvergenceTests

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open Domains.Economics.WeakConvergenceTests

variable {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S] {n : ℕ}

-- The test that rejects with the constant probability `a`, in the limiting problem.
def constLimiting (a : I) : LimitingTest S := ⟨fun _ => a, measurable_const⟩

-- The test that rejects with the constant probability `a` at every sample size.
def constSample (a : I) : SampleTest n := ⟨fun _ _ => a, fun _ => measurable_const⟩

-- The zero function, bounded and measurable.
def zeroFun : {f : S → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} :=
  ⟨fun _ => 0, measurable_const, 0, fun _ => by simp⟩

-- The constant test `a` has level `a`.
example (P : {κ : Kernel Θ S // IsMarkovKernel κ}) (Θ₀ : Set Θ) (a : I) :
    (constLimiting a).HasLevel P Θ₀ a := by
  have := P.2
  rw [LimitingTest.hasLevel_iff]
  intro θ _
  simp [constLimiting]

-- The weighted average power of the constant test `a` is `a`.
example (P : {κ : Kernel Θ S // IsMarkovKernel κ}) {Θ₁ : Set Θ} (w : ProbabilityMeasure Θ₁)
    (a : I) : (constLimiting a).weightedAveragePower P w = a := by
  have := P.2
  rw [LimitingTest.weightedAveragePower_eq]
  simp [constLimiting]

-- With `π₀ = 0`, every test satisfies the power constraint (5).
example (P : {κ : Kernel Θ S // IsMarkovKernel κ}) {Θ₁ : Set Θ} (φ : LimitingTest S) :
    φ.PowerConstraint P (fun _ : Θ₁ => 0) := by
  rw [LimitingTest.powerConstraint_iff]
  intro θ
  exact integral_nonneg fun x => (φ.toFun x).2.1

-- With `𝓕_S = {0}`, every test satisfies the moment constraint (6).
example (P : {κ : Kernel Θ S // IsMarkovKernel κ}) (α : ℝ) (Θ₀ : Set Θ) (φ : LimitingTest S) :
    φ.MomentConstraint P α Θ₀ {zeroFun} := by
  rw [LimitingTest.momentConstraint_iff]
  rintro θ - f rfl
  simp [zeroFun]

-- The zero function is a constraint function, for every measure.
example [TopologicalSpace S] (μ : Measure S) : ConstraintFunction μ :=
  ⟨fun _ => 0, measurable_const, ⟨0, fun _ => by simp⟩,
    Eventually.of_forall fun _ => continuousAt_const⟩

-- The constant test `a` has asymptotic level `a` in every class of models.
example (ℳ : Set (Model Θ n)) (Θ₀ : Set Θ) (a : I) :
    (constSample a : SampleTest n) ∈ testClass ℳ Θ₀ a := by
  rw [mem_testClass_iff]
  intro m _ θ _
  have h : ∀ T, ∫ _y, ((constSample (n := n) a).toFun T _y : ℝ) ∂m.law T θ = a := fun T => by
    have := m.isMarkovKernel_law T
    simp [constSample]
  simp only [h, limsup_const, le_refl]

-- With `π₀ = 0`, the constant test `a` satisfies the asymptotic power constraint (10).
example (ℳ : Set (Model Θ n)) {Θ₁ : Set Θ} (a : I) :
    (constSample a : SampleTest n).AsymptoticPowerConstraint ℳ (fun _ : Θ₁ => 0) := by
  rw [SampleTest.asymptoticPowerConstraint_iff]
  intro m _ θ
  have h : ∀ T, ∫ _y, ((constSample (n := n) a).toFun T _y : ℝ) ∂m.law T θ = a := fun T => by
    have := m.isMarkovKernel_law T
    simp [constSample]
  simp only [h, liminf_const]
  exact a.2.1

-- With `𝓕_S = {0}`, every test satisfies the asymptotic moment constraint (11).
example (ℳ : Set (Model Θ n)) (h : (T : ℕ) → {g : (Fin (n * T) → ℝ) → S // Measurable g})
    (α : ℝ) (Θ₀ : Set Θ) (φ : SampleTest n) :
    φ.AsymptoticMomentConstraint ℳ h α Θ₀ {zeroFun} := by
  rw [SampleTest.asymptoticMomentConstraint_iff]
  rintro m - θ - f rfl
  simp [zeroFun]

-- A setting with one parameter, the statistic `0` on the real line and the limiting law the unit
-- mass at `0`.
noncomputable def pointSetting : Setting Unit ℝ 1 where
  nullSet := Set.univ
  altSet := Set.univ
  statistic _ := ⟨fun _ => 0, measurable_const⟩
  limit := ⟨Kernel.const Unit (Measure.dirac 0), inferInstance⟩
  absolutelyContinuous_limit _ _ := Measure.AbsolutelyContinuous.rfl
  base := ()

-- The model whose data are `0` at every sample size.
noncomputable def pointModel : Model Unit 1 where
  law _ := Kernel.const Unit (Measure.dirac 0)
  isMarkovKernel_law _ := inferInstance

-- Its statistic has the limiting law at every sample size, so it is a model of interest: the
-- class of models of interest is not empty.
example : pointModel ∈ models pointSetting.limit pointSetting.statistic := by
  rw [mem_models_iff]
  intro θ
  have h : ∀ T, pointModel.statisticLaw pointSetting.statistic T θ =
      ⟨pointSetting.limit.1 θ, pointSetting.limit.2.isProbabilityMeasure θ⟩ := fun T => by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Model.coe_statisticLaw]
    simp [pointSetting, pointModel]
  simp only [h]
  exact tendsto_const_nhds

end DomainsTest.Economics.WeakConvergenceTests
