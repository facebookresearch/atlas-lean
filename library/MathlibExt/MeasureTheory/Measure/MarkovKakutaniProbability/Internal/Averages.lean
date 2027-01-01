/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Averages of the pushforwards of a measure

On a topological space with its Borel σ-algebra and `HasOuterApproxClosed`, let `T` be continuous
and `σ n` probability measures. Every weak cluster point as `n → ∞` of the average of the
pushforwards of `σ n` by `T^[0], …, T^[n]` is `T`-invariant (`map_eq_of_clusterPt_pushAvg`).
-/

@[expose] public section

namespace MathlibExt.MarkovKakutaniProbability.Internal

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [HasOuterApproxClosed Y]

/-- The average of the pushforwards of the measure `ν` under the iterates `T^[0], …, T^[n]` of a
map. -/
noncomputable def pushAvg (T : Y → Y) (ν : Measure Y) (n : ℕ) : Measure Y :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1), ν.map T^[k]

omit [HasOuterApproxClosed Y] in
private theorem integral_pushAvg {T : Y → Y} (hT : Measurable T) (ν : Measure Y) [IsFiniteMeasure ν]
    (f : Y →ᵇ ℝ) (n : ℕ) :
    ∫ x, f x ∂(pushAvg T ν n) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ x, f (T^[k] x) ∂ν := by
  unfold pushAvg
  rw [integral_smul_measure, integral_finsetSum_measure (fun k _ ↦ f.integrable _),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_map (hT.iterate k).aemeasurable f.continuous.aestronglyMeasurable]

omit [HasOuterApproxClosed Y] in
private theorem pushAvg_defect {T : Y → Y} (hT : Continuous T) (ν : Measure Y) [IsFiniteMeasure ν]
    (f : Y →ᵇ ℝ) (n : ℕ) :
    ∫ x, f x ∂((pushAvg T ν n).map T) - ∫ x, f x ∂(pushAvg T ν n) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * (∫ x, f (T^[n + 1] x) ∂ν - ∫ x, f x ∂ν) := by
  have hfin : IsFiniteMeasure (pushAvg T ν n) := ⟨by
    unfold pushAvg
    rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by positivity))
      (ENNReal.sum_lt_top.2 fun k _ ↦ measure_lt_top _ _)⟩
  rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have h1 := integral_pushAvg hT.measurable ν (f.compContinuous ⟨T, hT⟩) n
  have h2 := integral_pushAvg hT.measurable ν f n
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h1
  rw [h1, h2, ← mul_sub]
  congr 1
  have hshift : ∀ k, ∫ x, f (T (T^[k] x)) ∂ν = ∫ x, f (T^[k + 1] x) ∂ν := fun k ↦ by
    simp only [Function.iterate_succ_apply']
  simp_rw [hshift]
  rw [← Finset.sum_sub_distrib]
  have h := Finset.sum_range_sub (fun k ↦ ∫ x, f (T^[k] x) ∂ν) (n + 1)
  simpa using h

/-- On a topological space with its Borel σ-algebra and `HasOuterApproxClosed`, let `T` be
continuous and `σ n` probability measures. Every weak cluster point as `n → ∞` of the average of the
pushforwards of `σ n` by `T^[0], …, T^[n]` is `T`-invariant. -/
theorem map_eq_of_clusterPt_pushAvg {T : Y → Y} (hT : Continuous T)
    (σ : ℕ → Measure Y) [hσ : ∀ n, IsProbabilityMeasure (σ n)] (P : ℕ → ProbabilityMeasure Y)
    (hP : ∀ n, (P n : Measure Y) = pushAvg T (σ n) n) {μ : ProbabilityMeasure Y}
    (hμ : MapClusterPt μ atTop P) : (μ : Measure Y).map T = μ := by
  have hμT : IsProbabilityMeasure ((μ : Measure Y).map T) :=
    (μ.map T).2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [integral_map hT.aemeasurable f.continuous.aestronglyMeasurable]
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hT hμ (g := f) ?_
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) * (2 * ‖f‖)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * ‖f‖)
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  have hd := pushAvg_defect hT (σ n) f n
  rw [integral_map hT.aemeasurable f.continuous.aestronglyMeasurable, ← hP n] at hd
  have hb : ∀ S : Y → Y, ‖∫ x, f (S x) ∂(σ n)‖ ≤ ‖f‖ := fun S ↦ by
    simpa using norm_integral_le_of_norm_le_const (μ := σ n) (f := fun x ↦ f (S x))
      (C := ‖f‖) (Eventually.of_forall fun x ↦ f.norm_coe_le_norm _)
  have hsub : ‖∫ x, f (T^[n + 1] x) ∂(σ n) - ∫ x, f x ∂(σ n)‖ ≤ 2 * ‖f‖ :=
    (norm_sub_le _ _).trans (by simpa [two_mul] using add_le_add (hb T^[n + 1]) (hb id))
  simp only [Function.comp_apply]
  rw [hd, norm_mul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, Nat.cast_add_one, ← one_div]
  exact mul_le_mul_of_nonneg_left hsub (by positivity)

end MathlibExt.MarkovKakutaniProbability.Internal
