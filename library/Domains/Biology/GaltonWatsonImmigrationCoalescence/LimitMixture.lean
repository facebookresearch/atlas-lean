/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.ExponentialFamilies
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Mixing squared family shares over the number of survivors

Let `W` be a Poisson family measure of shape `γ > 0` and rate `2 / s` with `s > 0`, and let the
a.e. measurable count `N`, independent of `W`, have masses `negBinomialPMF γ (1 - u) j`.
With mutually independent rate-`2 / s` exponential sizes in the inner average, the expected
augmented share is the mixture of the fixed-count shares over `N`, including its mass at zero.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

private noncomputable def mass (μ : Measure ℝ) := (∫⁻ r, ENNReal.ofReal r ∂μ).toReal
private noncomputable def sqMass (μ : Measure ℝ) := (∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2) ∂μ).toReal

private noncomputable def share (γ : ℝ) (j : ℕ) := (γ + 2 * j) / ((γ + j) * (γ + j + 1))

private theorem share_bounds {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    0 < share γ j ∧ share γ j ≤ 2 := by
  have h : 0 < γ + (j : ℝ) := by positivity
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  unfold share
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
  nlinarith [sq_nonneg (γ + (j : ℝ))]

/-- The expectation in the macroscopic-cut limit is an explicit negative-binomial mixture.
The index zero is included and gives the unaugmented family share. -/
public theorem augmentedShare_negBinomial {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ}
    [IsProbabilityMeasure Q] {ω : ℕ → Θ → ℝ} {W : Θ → Measure ℝ} {N : Θ → ℕ}
    {s γ u : ℝ} (hs : 0 < s) (hγ : 0 < γ) (hW : PoissonCountsOn Q W (gammaJumpIntensity
      (2 / s) γ) (Ioi 0))
    (hω : ∀ i, HasLaw (ω i) (expMeasure (2 / s)) Q) (hi : iIndepFun ω Q)
    (hN : AEMeasurable N Q) (hpm : ∀ j, Q.real {x | N x = j} = negBinomialPMF γ (1 - u) j)
    (hNW : IndepFun N W Q) : (∫ x, augmentedShare Q ω (N x) (∫ r, r ∂W x) (∫ r : ℝ,
      r ^ 2 ∂W x) ∂Q) =
      ∑' j : ℕ, negBinomialPMF γ (1 - u) j * ((γ + 2 * j) / ((γ + j) * (γ + j + 1))) := by
  let w (i : ℕ) := (hω i).aemeasurable.mk (ω i)
  have hw (i : ℕ) : Measurable (w i) := (hω i).aemeasurable.measurable_mk
  have hew : ∀ᵐ x ∂Q, ∀ i, ω i x = w i x := ae_all_iff.mpr fun i => (hω i).aemeasurable.ae_eq_mk
  let K (j : ℕ) (μ : Measure ℝ) := ∫ y, ((∑ i ∈ Finset.range j, (w i y) ^ 2) + sqMass μ) /
    ((∑ i ∈ Finset.range j, w i y) + mass μ) ^ 2 ∂Q
  have hm : Measurable mass := (Measure.measurable_lintegral (f := fun r : ℝ => ENNReal.ofReal r)
    (by fun_prop)).ennreal_toReal
  have hsq : Measurable sqMass := (Measure.measurable_lintegral
    (f := fun r : ℝ => ENNReal.ofReal (r ^ 2)) (by fun_prop)).ennreal_toReal
  have hKj (j : ℕ) : Measurable (K j) := by
    let f (z : Measure ℝ × Θ) := ((∑ i ∈ Finset.range j, (w i z.2) ^ 2) + sqMass z.1) /
      ((∑ i ∈ Finset.range j, w i z.2) + mass z.1) ^ 2
    have hf : Measurable f := by dsimp [f]; fun_prop
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have hK : Measurable (Function.uncurry K) := measurable_from_prod_countable_right hKj
  have hKpos (j) (μ) : 0 ≤ K j μ := integral_nonneg fun y => div_nonneg
    (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) ENNReal.toReal_nonneg) (sq_nonneg _)
  have hversions : ∀ᵐ x ∂Q, ∀ j, K j (W x) = augmentedShare Q ω j (∫ r, r ∂W x) (∫ r : ℝ,
    r ^ 2 ∂W x) := by
    filter_upwards [hW.2.2.1] with x hx
    have he : ∀ᵐ r ∂W x, r ∈ Ioi (0 : ℝ) := mem_ae_iff.mpr hx
    have hfirst : (∫ r, r ∂W x) = mass (W x) := integral_eq_lintegral_of_nonneg_ae
      (he.mono fun r hr => hr.le) measurable_id.aestronglyMeasurable
    have hsecond : (∫ r : ℝ, r ^ 2 ∂W x) = sqMass (W x) := integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun r => sq_nonneg r) (by fun_prop)
    intro j
    unfold K augmentedShare
    rw [hfirst, hsecond]
    apply integral_congr_ae
    filter_upwards [hew] with y hy
    simp only [hy]
  let M := Q.map W
  let C := Q.map N
  have hprobM : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hW.2.1).2 inferInstance
  have hprobC : IsProbabilityMeasure C :=
    (Measure.isProbabilityMeasure_map_iff hN).2 inferInstance
  have hmean (j : ℕ) : (∫ μ, K j μ ∂M) = share γ j := by
    rw [show (∫ μ, K j μ ∂M) = ∫ x, K j (W x) ∂Q from
      integral_map hW.2.1 (hKj j).aestronglyMeasurable]
    exact (integral_congr_ae (hversions.mono fun x hx => hx j)).trans
      (augmentedShare_integral hs hγ hW hω hi j)
  have hiK (j : ℕ) : Integrable (K j) M := by
    by_contra hn
    exact (share_bounds hγ j).1.ne' ((hmean j).symm.trans (integral_undef hn))
  have his : Integrable (share γ) C := Integrable.of_bound measurable_from_nat.aestronglyMeasurable
    2 (ae_of_all _ fun j => by
      rw [Real.norm_of_nonneg (share_bounds hγ j).1.le]; exact (share_bounds hγ j).2)
  have hp : Integrable (Function.uncurry K) (C.prod M) := by
    apply (integrable_prod_iff hK.aestronglyMeasurable).2
    refine ⟨ae_of_all _ hiK, ?_⟩
    simpa only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hKpos _ _), hmean] using his
  rw [integral_congr_ae (hversions.mono fun x hx => (hx (N x)).symm)]
  change (∫ x, Function.uncurry K (N x, W x) ∂Q) = _
  rw [← integral_map (hN.prodMk hW.2.1) hK.aestronglyMeasurable,
    hNW.map_prod_eq_prod_map_map hN hW.2.1, integral_prod _ hp]
  simp only [Function.uncurry_apply_pair]
  change (∫ j, ∫ μ, K j μ ∂M ∂C) = _
  simp_rw [hmean]
  rw [integral_countable his]
  apply tsum_congr
  intro j
  have hc : C.real {j} = negBinomialPMF γ (1 - u) j :=
    (map_measureReal_apply_of_aemeasurable hN (measurableSet_singleton _)).trans (hpm j)
  rw [hc, smul_eq_mul]; rfl

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
