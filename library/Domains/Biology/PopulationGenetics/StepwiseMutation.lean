/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonKernel
public import MathlibExt.Probability.Distributions.ExponentialMoments
public import MathlibExt.Probability.InfinitelyDivisible
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Analysis.SpecialFunctions.IntegralInvAddMulCos
import Domains.Biology.PopulationGenetics.Haldane

/-!
# Identity in state under stepwise mutation

At a fixed coalescence time we draw two independent displacements from the ancestral
allele. Each displacement mixes convolution powers of the fair sign law over a Poisson
mutation count. Averaging a cosine over the frequency interval `[0, π]` detects equality
of the two integer displacements, including returns caused by cancelling mutations.
-/

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Analysis.SpecialFunctions.IntegralInvAddMulCosWanted

noncomputable section

namespace MathlibExt.Biology.PopulationGenetics.StepwiseMutation

/-- Given `n` mutations, the displacement on a lineage is the sum of `n` independent
steps, each `1` or `-1` with equal probability. Zero mutations give displacement zero. -/
@[expose] public def walkKernel : Kernel ℕ ℤ :=
  ⟨(bernoulliMeasure 1 (-1 : ℤ) ⟨1 / 2, by constructor <;> norm_num⟩).convPow,
    measurable_from_nat⟩

public instance instIsMarkovKernelWalk : IsMarkovKernel walkKernel :=
  ⟨fun n => Measure.isProbabilityMeasure_convPow n⟩

/-- Displacement given coalescence time `t`. The count has Poisson mean `θ t / 2`
(truncated at zero), and the independent fair steps are drawn independently of the
count and time. -/
@[expose] public def lineageKernel (θ : ℝ) : Kernel ℝ ℤ :=
  walkKernel ∘ₖ poissonMeasureKernel.comap (fun t : ℝ => (θ * t / 2).toNNReal) (by fun_prop)

public instance instIsMarkovKernelLineage (θ : ℝ) : IsMarkovKernel (lineageKernel θ) := by
  unfold lineageKernel
  infer_instance

/-- Law of `(T, S₁, S₂)` for two genes: `T` has exponential rate one; conditionally on
`T`, the lineages independently draw their Poisson counts and sum their fair steps
according to `lineageKernel θ`. The states for ancestral allele `a` are `a + S₁, a + S₂`. -/
@[expose] public def pairLaw (θ : ℝ) : Measure (ℝ × ℤ × ℤ) :=
  expMeasure 1 ⊗ₘ (lineageKernel θ ×ₖ lineageKernel θ)

public instance instIsProbabilityMeasurePairLaw (θ : ℝ) : IsProbabilityMeasure (pairLaw θ) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  unfold pairLaw
  infer_instance

private lemma integrable_phase {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun x => cos (f x)) μ :=
  .of_bound (measurable_cos.comp hf).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa using abs_cos_le_one (f x))

-- Keeping an arbitrary phase lets us integrate out the two branches in succession.
private lemma integral_cos_walk (n : ℕ) (w b : ℝ) :
    ∫ z, cos (z * w + b) ∂walkKernel n = cos b * cos w ^ n := by
  let ν := bernoulliMeasure 1 (-1 : ℤ) ⟨1 / 2, by constructor <;> norm_num⟩
  change ∫ z, cos (z * w + b) ∂ν.convPow n = _
  induction n with
  | zero => simp [Measure.convPow_zero]
  | succ n ih =>
    have := Measure.isProbabilityMeasure_convPow (ν := ν) n
    rw [Measure.convPow_succ, integral_conv (integrable_phase (measurable_of_countable _))]
    have step (x : ℤ) : (∫ y, cos (↑(x + y) * w + b) ∂ν) = cos (x * w + b) * cos w := by
      rw [integral_bernoulliMeasure]
      simp only [Int.cast_add, Int.cast_one, Int.cast_neg, smul_eq_mul]
      rw [show (x + 1 : ℝ) * w + b = (x * w + b) + w by ring,
        show (x + -1 : ℝ) * w + b = (x * w + b) - w by ring, cos_add, cos_sub]
      ring
    simp_rw [step]
    rw [integral_mul_const, ih, pow_succ, mul_assoc]

private lemma integral_cos_lineage (θ t w b : ℝ) :
    ∫ z, cos (z * w + b) ∂lineageKernel θ t =
      cos b * exp (((θ * t / 2).toNNReal : ℝ) * (cos w - 1)) := by
  unfold lineageKernel
  rw [Kernel.integral_comp (integrable_phase (measurable_of_countable _)),
    Kernel.comap_apply, poissonMeasureKernel_apply]
  simp_rw [integral_cos_walk]
  rw [integral_const_mul, ← Haldane.pgf_poissonMeasure, MathlibExt.Probability.pgf_def]
  rfl

private lemma integral_cos_pair (θ : ℝ) (hθ : 0 < θ) (w : ℝ) :
    ∫ p, cos (↑(p.2.1 - p.2.2) * w) ∂pairLaw θ = 1 / (1 + θ * (1 - cos w)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have branch (t : ℝ) :
      (∫ p : ℤ × ℤ, cos (↑(p.1 - p.2) * w) ∂(lineageKernel θ ×ₖ lineageKernel θ) t) =
        exp (((θ * t / 2).toNNReal : ℝ) * (cos w - 1)) ^ 2 := by
    rw [Kernel.prod_apply, integral_prod _ (integrable_phase (measurable_of_countable _))]
    have phase (x y : ℤ) : (↑(x - y) : ℝ) * w = y * (-w) + x * w := by push_cast; ring
    simp_rw [phase, integral_cos_lineage, cos_neg]
    rw [integral_mul_const]
    simpa [sq] using congrArg (fun v => v * exp (((θ * t / 2).toNNReal : ℝ) * (cos w - 1)))
      (integral_cos_lineage θ t w 0)
  unfold pairLaw
  rw [Measure.integral_compProd (integrable_phase (by fun_prop))]
  simp_rw [branch]
  rw [integral_expMeasure_eq_setIntegral one_pos]
  have hpos : 0 < 1 + θ * (1 - cos w) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hθ.le (sub_nonneg.mpr (cos_le_one w)))
  calc
    _ = ∫ t in Set.Ioi (0 : ℝ), exp (-(1 + θ * (1 - cos w)) * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht' : 0 < t := ht
      rw [Real.coe_toNNReal _ (by positivity), one_mul, one_mul, sq, ← exp_add, ← exp_add]
      congr 1
      ring
    _ = _ := by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hpos), mul_zero, exp_zero, neg_div_neg_eq]

private lemma integral_cos_difference (x y : ℤ) :
    (∫ w in 0..π, cos (↑(x - y) * w)) = if x = y then π else 0 := by
  by_cases h : x = y
  · simp [h, intervalIntegral.integral_const]
  have hn : (↑(x - y) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h
  rw [ite_eq_right h, intervalIntegral.integral_comp_mul_left cos hn, integral_cos,
    sin_int_mul_pi, mul_zero, sin_zero, sub_zero, smul_zero]

private lemma half_period (θ : ℝ) (hθ : 0 < θ) :
    1 / π * (∫ w in 0..π, 1 / (1 + θ * (1 - cos w))) = 1 / √(1 + 2 * θ) := by
  let f := fun w : ℝ => 1 / (1 + θ * (1 - cos w))
  have hc : Continuous f := by
    refine continuous_const.div (by fun_prop) fun w => ne_of_gt ?_
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hθ.le (sub_nonneg.mpr (cos_le_one w)))
  have hsymm : (∫ w in π..2 * π, f w) = ∫ w in 0..π, f w := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f (2 * π)
    rw [show 2 * π - π = π by ring, sub_zero] at h
    simpa only [f, cos_two_pi_sub] using h.symm
  have hfull : (∫ w in 0..2 * π, f w) = 2 * π / √(1 + 2 * θ) := by
    have hab : 1 + θ > |-θ| := by rw [abs_neg, abs_of_pos hθ]; linarith
    have h := integral_one_div_add_mul_cos_eq (1 + θ) (-θ) hab
    rw [show (1 + θ) ^ 2 - (-θ) ^ 2 = 1 + 2 * θ by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun w _ => ?_
    dsimp [f]
    ring_nf
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π (2 * π)), hsymm] at hfull
  change 1 / π * (∫ w in 0..π, f w) = _
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff pi_pos.ne']
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [two_mul, hfull]
  ring

/-- **Identity in state under stepwise mutation.** For `θ > 0` and any integer ancestral
state `a`, take `T` exponential of rate one. Given `T`, draw independent Poisson counts
of mean `θ T / 2` on the two lineages. Their displacements `S₁, S₂` sum independent
fair `±1` steps independent of `T` and the counts. Under this law the probability of
`a + S₁ = a + S₂` is the average of `1 / (1 + θ (1 - cos w))` over `[0, π]`, which
equals `1 / √(1 + 2 θ)`.

Source: [M. Kimmel et al., *Signatures of population expansion in microsatellite repeat data*
(p. 1923, (12)–(13); Appendix, p. 1930)][kimmel1998signatures] (not read; unverified) -/
public theorem identity_in_state (θ : ℝ) (hθ : 0 < θ) (a : ℤ) :
    (pairLaw θ).real {p | a + p.2.1 = a + p.2.2} =
      1 / π * (∫ w in 0..π, 1 / (1 + θ * (1 - cos w))) ∧
    1 / π * (∫ w in 0..π, 1 / (1 + θ * (1 - cos w))) = 1 / √(1 + 2 * θ) := by
  refine ⟨?_, half_period θ hθ⟩
  let D := {p : ℝ × ℤ × ℤ | a + p.2.1 = a + p.2.2}
  have hD : MeasurableSet D := by
    simp only [D, add_right_inj]
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  let F := fun (p : ℝ × ℤ × ℤ) (w : ℝ) => cos (↑(p.2.1 - p.2.2) * w)
  have hF : Integrable (Function.uncurry F)
      ((pairLaw θ).prod (volume.restrict (Set.Ioc 0 π))) := by
    unfold F Function.uncurry
    exact integrable_phase (by fun_prop)
  have hpoint (p : ℝ × ℤ × ℤ) :
      D.indicator (1 : ℝ × ℤ × ℤ → ℝ) p = 1 / π * ∫ w in Set.Ioc 0 π, F p w := by
    rw [← intervalIntegral.integral_of_le pi_pos.le, integral_cos_difference]
    by_cases heq : p.2.1 = p.2.2 <;> simp [D, heq, pi_pos.ne']
  rw [← integral_indicator_one hD]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_integral_swap hF, intervalIntegral.integral_of_le pi_pos.le]
  simp_rw [F, integral_cos_pair θ hθ]

end MathlibExt.Biology.PopulationGenetics.StepwiseMutation
