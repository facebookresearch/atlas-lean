/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.QuasiSureFramework
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for the quasi-sure framework

The capacity is monotone, the empty set is polar and `𝕃` receives the classes of `C_b(Ω)`; the zero
process is elementary, and `ℋ` receives the classes of the elementary processes; and the point mass
at the zero path is a martingale measure, so that `{δ₀}` satisfies `H(μ)` for every volatility bound
measure `μ`, and the capacity of `1` for `{δ₀}` is `1`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Domains.Economics.Finance.QuasiSureFramework

variable {T : ℝ≥0}

example (𝔓 : Set (Measure (PathSpace T))) (g g' : PathSpace T → EReal)
    (h : ∀ ω, (g ω).abs ≤ (g' ω).abs) : pathCapacity 𝔓 g ≤ pathCapacity 𝔓 g' :=
  le_iInf₂ fun f hf ↦ le_iInf fun hg' ↦ iInf₂_le_of_le f hf <| iInf_le_of_le
    (fun ω ↦ (h ω).trans (hg' ω)) le_rfl

/-- The zero function has capacity `0`. -/
private theorem pathCapacity_zero (𝔓 : Set (Measure (PathSpace T))) : pathCapacity 𝔓 0 = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf₂_le_of_le (fun _ ↦ 0) lowerSemicontinuous_const <| iInf_le_of_le
    (fun ω ↦ by simp) le_rfl).trans (le_of_eq ?_)
  refine le_antisymm (iSup₂_le fun φ hφ ↦ ?_) bot_le
  have : (φ : PathSpace T → ℝ) = 0 := by
    funext ω
    exact le_antisymm (by simpa using (hφ ω).2) (hφ ω).1
  simp [boundedCapacity, this]

example (𝔓 : Set (Measure (PathSpace T))) : IsCapacityPolar 𝔓 ∅ := by
  simpa [IsCapacityPolar, setPathCapacity, Pi.zero_def] using pathCapacity_zero 𝔓

/-- A bounded continuous function is a capacity limit of bounded continuous functions, so `𝕃`
receives the classes of `C_b(Ω)`. -/
example (𝔓 : Set (Measure (PathSpace T))) (f : PathSpace T →ᵇ ℝ) : IsCapacityLimit 𝔓 f :=
  ⟨fun _ ↦ f, by simpa [Pi.zero_def] using pathCapacity_zero 𝔓⟩

example : IsElementaryProcess T 0 :=
  ⟨0, ![0, T], 0, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl,
    fun _ ↦ measurable_const, fun s ω ↦ by simp⟩

/-- An elementary process has measurable time sections and is a capacity limit of elementary
processes, so `ℋ` receives the classes of the elementary processes. -/
example (𝔓 : Set (Measure (PathSpace T))) (μ : Measure ℝ) {h : ℝ≥0 → PathSpace T → ℝ}
    (hh : IsElementaryProcess T h) : IsIntegrandLimit 𝔓 μ h := by
  refine ⟨fun ω ↦ ?_, fun _ ↦ h, fun _ ↦ hh, ?_⟩
  · obtain ⟨N, t, k, -, -, -, -, hs⟩ := hh
    simp only [hs]
    exact (Finset.measurable_sum _ fun i _ ↦ (measurable_const.indicator measurableSet_Ioc).comp
      measurable_real_toNNReal).aemeasurable
  · simpa [integrandSeminorm, Pi.zero_def] using pathCapacity_zero 𝔓

/-- The zero path. -/
private def zeroPath : PathSpace T := ⟨0, rfl⟩

/-- For the single martingale measure `δ₀`, the capacity of the constant `1` is `1`, as the
source's `c(1) = 1`. -/
example : pathCapacity {Measure.dirac (zeroPath (T := T))} (fun _ ↦ 1) = 1 := by
  have habs : (1 : EReal).abs = 1 := by
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.abs_def]
    simp
  apply le_antisymm
  · refine iInf₂_le_of_le (fun _ ↦ 1) lowerSemicontinuous_const <|
      iInf_le_of_le (fun ω ↦ habs.le) ?_
    refine iSup₂_le fun φ hφ ↦ iSup₂_le fun P hP ↦ ?_
    rw [Set.mem_singleton_iff] at hP
    subst hP
    refine (eLpNorm_le_of_ae_bound (C := 1) φ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (hφ ω).1]
      exact ENNReal.ofReal_le_one.mp (hφ ω).2
    · simp
  · refine le_iInf₂ fun f _ ↦ le_iInf fun hfg ↦ ?_
    refine le_iSup₂_of_le (BoundedContinuousFunction.const _ 1)
      (fun ω ↦ ⟨by simp, by simpa [habs] using hfg ω⟩) ?_
    refine le_iSup₂_of_le (Measure.dirac zeroPath) rfl (le_of_eq ?_)
    rw [show ((BoundedContinuousFunction.const (PathSpace T) (1 : ℝ) : PathSpace T → ℝ)) =
      fun _ ↦ 1 from rfl, eLpNorm_const _ (by norm_num) (NeZero.ne _)]
    simp

private theorem pathCoord_ae_zero (t : ℝ≥0) :
    pathCoord T t =ᵐ[Measure.dirac (zeroPath (T := T))] 0 := by
  have hm : MeasurableSet {ω : PathSpace T | pathCoord T t ω = 0} :=
    measurableSet_eq_fun (continuous_pathCoord t).measurable measurable_const
  exact (ae_dirac_iff hm).2 rfl

private theorem martingale_of_ae_zero {X : ℝ≥0 → PathSpace T → ℝ}
    (hX : StronglyAdapted (canonicalFiltration T) X)
    (h0 : ∀ t, X t =ᵐ[Measure.dirac (zeroPath (T := T))] 0) :
    Martingale X (canonicalFiltration T) (Measure.dirac zeroPath) :=
  ⟨hX, fun s t _ ↦ (condExp_congr_ae (h0 t)).trans <| by
    rw [condExp_zero]
    exact (h0 s).symm⟩

example (μ : Measure ℝ) (hμ : IsVolatilityBound T μ) :
    SatisfiesH T μ {Measure.dirac zeroPath} := by
  have hadapt : StronglyAdapted (canonicalFiltration T) (pathCoord T) :=
    Filtration.stronglyAdapted_natural _
  refine ⟨hμ, fun P hP ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hP
  subst hP
  refine ⟨⟨inferInstance, martingale_of_ae_zero hadapt pathCoord_ae_zero⟩, 0,
    ⟨stronglyAdapted_zero ℝ _, Filter.Eventually.of_forall fun _ ↦
      ⟨rfl, continuous_const, monotone_const⟩, ?_⟩,
    Filter.Eventually.of_forall fun ω s t hst _ ↦ ?_⟩
  · refine martingale_of_ae_zero (fun t ↦ ((hadapt t).pow 2).sub stronglyMeasurable_const)
      fun t ↦ ?_
    filter_upwards [pathCoord_ae_zero t] with ω hω
    simp [hω]
  · have := hμ.1
    simp only [Pi.zero_apply, sub_self, sub_nonneg, distributionFunction]
    exact measureReal_mono (Set.Icc_subset_Icc_right (by exact_mod_cast hst))

end Domains.Economics.Finance.QuasiSureFramework
