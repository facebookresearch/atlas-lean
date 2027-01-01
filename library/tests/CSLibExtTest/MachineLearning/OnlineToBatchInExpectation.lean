/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.AnytimeOnlineToBatch
import CSLibExt.MachineLearning.OnlineToBatchInExpectation
import Mathlib.Tactic

/-!
# Tests for the online-to-batch conversion in expectation

* Before the first round the history is trivial: the $\sigma$-algebra of no example is $\bot$.
* The decisions $1$ and $3$ of a learner that ignores its history have average $2$ after two
  rounds, and the average of no decision is $0$.
* In a real inner product space the averaged hypothesis of $t + 1$ rounds is the weighted average of
  `AnytimeOnlineToBatch` with all weights $1$.
* In the protocol, the conditional expectation of an integrable incurred loss given the past is
  the risk of the decision.
* With losses bounded by $M$ and convex in the hypothesis on a convex set $K$, and a regret at
  most $R$ against $u$ on every sample, the expected risk of the averaged hypothesis is at most
  $L_D(u) + R/T$.

The examples of the first three items assume nothing. That of the fourth assumes the protocol and an
integrable incurred loss; the last assumes the protocol, a convex set $K$, the bound $M$, the
convexity of the loss, a comparator $u$ in $K$, the pathwise regret bound against $u$ and the almost
everywhere strong measurability of the risk of the average.
-/

namespace CSLibExt.MachineLearning.OnlineToBatchInExpectationTest

open MeasureTheory ProbabilityTheory CSLibExt.MachineLearning.OnlineToBatch
open CSLibExt.MachineLearning.GeneralizationBounds

example {Ω 𝒵 : Type*} [MeasurableSpace 𝒵] (z : ℕ → Ω → 𝒵) : pastSigma z 0 = ⊥ := by
  simp [pastSigma]

-- A learner that plays $2t + 1$ at round $t$, whatever the history.
private def oddLearner : (t : ℕ) → (Fin t → Unit) → ℝ := fun t _ => 2 * t + 1

example (ω : Unit) : averagedHypothesis oddLearner (fun _ _ => ()) 2 ω = 2 := by
  simp [averagedHypothesis, decision, oddLearner, Finset.sum_range_succ]
  norm_num

example (ω : Unit) : averagedHypothesis oddLearner (fun _ _ => ()) 0 ω = 0 := by
  simp [averagedHypothesis]

example {Ω 𝒵 E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : (t : ℕ) → (Fin t → 𝒵) → E) (z : ℕ → Ω → 𝒵) (t : ℕ) (ω : Ω) :
    averagedHypothesis A z (t + 1) ω =
      Cslib.MachineLearning.AnytimeOnlineToBatch.anytimeAverage (fun _ => 1)
        (fun s => decision A z s ω) t := by
  simp [averagedHypothesis, Cslib.MachineLearning.AnytimeOnlineToBatch.anytimeAverage,
    Finset.centerMass]

variable {Ω 𝒵 E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] {μ : Measure Ω}
  {D : Measure 𝒵} [IsProbabilityMeasure D] {K : Set E} {ℓ : E → 𝒵 → ℝ} {T : ℕ}
  {z : ℕ → Ω → 𝒵} {A : (t : ℕ) → (Fin t → 𝒵) → E}

example (hP : IsIidOnlineProtocol μ D K ℓ T z A) {t : ℕ} (ht : t < T)
    (hint : Integrable (fun ω => ℓ (decision A z t ω) (z t ω)) μ) :
    μ[fun ω => ℓ (decision A z t ω) (z t ω) | pastSigma z t] =ᵐ[μ]
      fun ω => risk ℓ D (decision A z t ω) :=
  condExp_incurredLoss_ae_eq_risk hP ht hint

example [AddCommGroup E] [Module ℝ E] (hP : IsIidOnlineProtocol μ D K ℓ T z A)
    (hK : Convex ℝ K) {M : ℝ} (hM : ∀ w ∈ K, ∀ x, |ℓ w x| ≤ M)
    (hconv : ∀ x, ConvexOn ℝ K fun w => ℓ w x) {u : E} (hu : u ∈ K) {R : ℝ}
    (hreg : ∀ ω, ∑ t ∈ Finset.range T, (ℓ (decision A z t ω) (z t ω) - ℓ u (z t ω)) ≤ R)
    (havg : AEStronglyMeasurable (fun ω => risk ℓ D (averagedHypothesis A z T ω)) μ) :
    ∫ ω, risk ℓ D (averagedHypothesis A z T ω) ∂μ ≤ risk ℓ D u + R / T := by
  have := hP.indep.isProbabilityMeasure
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hP.pos
  -- the risk is convex on K
  have hrisk : ConvexOn ℝ K (risk ℓ D) := by
    refine ⟨hK, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy := hK hx hy ha hb hab
    calc risk ℓ D (a • x + b • y) = ∫ v, ℓ (a • x + b • y) v ∂D := rfl
      _ ≤ ∫ v, (a * ℓ x v + b * ℓ y v) ∂D := integral_mono (hP.integrable_loss _ hxy)
          (((hP.integrable_loss x hx).const_mul a).add ((hP.integrable_loss y hy).const_mul b))
          fun v => by simpa only [smul_eq_mul] using (hconv v).2 hx hy ha hb hab
      _ = a • risk ℓ D x + b • risk ℓ D y := by
          rw [integral_add ((hP.integrable_loss x hx).const_mul a)
            ((hP.integrable_loss y hy).const_mul b), integral_const_mul, integral_const_mul]
          rfl
  -- the incurred losses and the risk of the average are integrable
  have hinc : ∀ t < T, Integrable (fun ω => ℓ (decision A z t ω) (z t ω)) μ := fun t ht => by
    have hle : pastSigma z (t + 1) ≤ ‹MeasurableSpace Ω› := iSup₂_le fun i hi =>
      (hP.measurable_example i (lt_of_lt_of_le hi (Nat.succ_le_of_lt ht))).comap_le
    refine Integrable.of_bound
      ((measurable_incurredLoss_pastSigma hP ht).mono hle le_rfl).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hM _ (hP.mem t ht _) _
  have havg_int : Integrable (fun ω => risk ℓ D (averagedHypothesis A z T ω)) μ := by
    refine Integrable.of_bound havg M (Filter.Eventually.of_forall fun ω => ?_)
    have hmem : averagedHypothesis A z T ω ∈ K := by
      rw [averagedHypothesis, Finset.smul_sum]
      exact hK.sum_mem (fun _ _ => inv_nonneg.2 hTpos.le) (by simp [hTpos.ne'])
        fun t ht => hP.mem t (Finset.mem_range.1 ht) _
    calc ‖risk ℓ D (averagedHypothesis A z T ω)‖
        ≤ ∫ v, ‖ℓ (averagedHypothesis A z T ω) v‖ ∂D := norm_integral_le_integral_norm _
      _ ≤ ∫ _v, M ∂D := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const M) (Filter.Eventually.of_forall fun v => by
            change ‖ℓ (averagedHypothesis A z T ω) v‖ ≤ M
            rw [Real.norm_eq_abs]; exact hM _ hmem v)
      _ = M := by simp
  have h := integral_risk_averagedHypothesis_sub_le hP hrisk hinc havg_int hu
  have hu_int : ∀ t < T, Integrable (fun ω => ℓ u (z t ω)) μ := fun t ht =>
    Integrable.of_bound ((hP.measurable_loss u hu).comp
      (hP.measurable_example t ht)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM u hu _)
  have hsum : Integrable
      (fun ω => ∑ t ∈ Finset.range T, (ℓ (decision A z t ω) (z t ω) - ℓ u (z t ω))) μ :=
    integrable_finsetSum (Finset.range T)
      (f := fun t ω => ℓ (decision A z t ω) (z t ω) - ℓ u (z t ω))
      fun t ht => (hinc t (Finset.mem_range.1 ht)).sub (hu_int t (Finset.mem_range.1 ht))
  have hR : ∫ ω, ∑ t ∈ Finset.range T, (ℓ (decision A z t ω) (z t ω) - ℓ u (z t ω)) ∂μ ≤ R := by
    calc ∫ ω, ∑ t ∈ Finset.range T, (ℓ (decision A z t ω) (z t ω) - ℓ u (z t ω)) ∂μ
        ≤ ∫ _ω, R ∂μ := integral_mono hsum (integrable_const R) hreg
      _ = R := by simp
  have := div_le_div_of_nonneg_right hR hTpos.le
  linarith

end CSLibExt.MachineLearning.OnlineToBatchInExpectationTest
