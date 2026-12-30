/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Offspring moments in the accelerated generator

The uniform moment of order greater than two makes the second-moment tails small uniformly
in the carrying capacity. This permits integrating the quadratic remainder against offspring
measures that vary with capacity. Only finitely many offspring numbers at a time need pointwise
convergence of the coefficients.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

/-- The scaled difference `K * (offspringMean (μ K) - m)` tends to `s`,
`offspringSecondMoment (μ K)` tends to `v`, and some moment of the offspring number of
order greater than two is uniformly bounded. The two net Bochner integrals are zero when their
respective integrands are nonintegrable. For finite measures the higher moment bound
makes both net integrands integrable. -/
structure OffspringScaling (μ : ℕ → Measure ℕ) (m s v : ℝ) : Prop where
  mean : Tendsto (fun K : ℕ => (K : ℝ) * (offspringMean (μ K) - m)) atTop (𝓝 s)
  second : Tendsto (fun K => offspringSecondMoment (μ K)) atTop (𝓝 v)
  higher : ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ≥0, ∀ K, ∫⁻ i, (i : ℝ≥0∞) ^ (2 + η) ∂μ K ≤ C

namespace OffspringScaling

variable {μ : ℕ → Measure ℕ} {m s v : ℝ}

private lemma higher_real (hμ : OffspringScaling μ m s v) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ K,
      Integrable (fun i : ℕ => (i : ℝ) ^ (2 + η)) (μ K) ∧
      (∫ i, (i : ℝ) ^ (2 + η) ∂μ K) ≤ C := by
  obtain ⟨η, hη, C, hC⟩ := hμ.higher
  refine ⟨η, hη, C, C.coe_nonneg, fun K => ?_⟩
  have hn : 0 ≤ᵐ[μ K] fun i : ℕ => (i : ℝ) ^ (2 + η) :=
    .of_forall fun i => Real.rpow_nonneg (Nat.cast_nonneg i) _
  have he (i : ℕ) : ENNReal.ofReal ((i : ℝ) ^ (2 + η)) = (i : ℝ≥0∞) ^ (2 + η) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_natCast]
  have hi : Integrable (fun i : ℕ => (i : ℝ) ^ (2 + η)) (μ K) := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2 ?_⟩
    simp_rw [he]
    exact (hC K).trans_lt ENNReal.coe_lt_top
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff C.coe_nonneg, ofReal_integral_eq_lintegral_ofReal hi hn]
  simpa only [he, ENNReal.ofReal_coe_nnreal] using hC K

/-- If `OffspringScaling μ m s v` holds, then for every natural `K` the real offspring count
`i ↦ (i : ℝ)` is integrable under `μ K`. -/
lemma integrable_offspring (hμ : OffspringScaling μ m s v) (K : ℕ) :
    Integrable (fun i : ℕ => (i : ℝ)) (μ K) := by
  obtain ⟨η, hη, _, _, h⟩ := hμ.higher_real
  refine (h K).1.mono' Measurable.of_discrete.aestronglyMeasurable (.of_forall fun i => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nat.cast_zero]; positivity
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ i by exact_mod_cast hi) (show (1 : ℝ) ≤ 2 + η by linarith)

variable [∀ K, IsFiniteMeasure (μ K)]

private lemma integrable_square (hμ : OffspringScaling μ m s v) (K : ℕ) :
    Integrable (fun i : ℕ => ((i : ℝ) - 1) ^ 2) (μ K) := by
  obtain ⟨η, hη, _, _, h⟩ := hμ.higher_real
  refine ((h K).1.add (integrable_const (1 : ℝ))).mono'
    Measurable.of_discrete.aestronglyMeasurable (.of_forall fun i => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [Nat.cast_zero, zero_sub, neg_sq, one_pow, Pi.add_apply]
    exact le_add_of_nonneg_left (by positivity)
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 := Real.rpow_le_rpow_of_exponent_le h1 (show (2 : ℝ) ≤ 2 + η by linarith)
  rw [Real.rpow_two] at h2
  change _ ≤ (i : ℝ) ^ (2 + η) + 1
  nlinarith

private lemma small_tails {η δ B : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hB : 0 ≤ B) :
    ∀ᶠ i : ℕ in atTop, ((i : ℝ) - 1) ^ 2 * B ≤ δ * (i : ℝ) ^ (2 + η) := by
  filter_upwards [eventually_gt_atTop 0,
    ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (B / δ))] with i hi h
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : B ≤ δ * (i : ℝ) ^ η := (div_le_iff₀' hδ).mp h
  rw [Real.rpow_add (by positivity : 0 < (i : ℝ)), Real.rpow_two, mul_left_comm]
  exact mul_le_mul (by nlinarith) h2 hB (sq_nonneg _)

variable {k : ℕ → ℕ}

/-- If the measures are finite and satisfy `OffspringScaling`, and `k n` tends to infinity,
the integral of the squared net increment times an eventually uniformly bounded sequence of
coefficients tending pointwise to zero tends to zero. -/
lemma weighted_error (hμ : OffspringScaling μ m s v) (hk : Tendsto k atTop atTop)
    {a : ℕ → ℕ → ℝ} (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 0))
    {B : ℝ} (hb : ∀ᶠ n in atTop, ∀ i, |a n i| ≤ B) :
    Tendsto (fun n => ∫ i, ((i : ℝ) - 1) ^ 2 * a n i ∂μ (k n)) atTop (𝓝 0) := by
  obtain ⟨η, hη, C, hC, hc⟩ := hμ.higher_real
  obtain ⟨_, hb'⟩ := hb.exists
  have hB := (abs_nonneg _).trans (hb' 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (|v| + 1 + C + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (small_tails hη hδ hB)
  have hfin : ∀ᶠ n in atTop, ∀ i ∈ Set.Iio N, |a n i| < δ :=
    (eventually_all_finite (Set.finite_Iio N)).mpr fun i _ =>
      (ha i).abs.eventually (gt_mem_nhds (by simpa only [abs_zero] using hδ))
  filter_upwards [hfin, hb, (hμ.second.comp hk).eventually
    (gt_mem_nhds ((le_abs_self v).trans_lt (lt_add_one _)))] with n hn hb₁ hv
  have hi := hμ.integrable_square (k n)
  have hj := (hc (k n)).1
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((hi.const_mul δ).add (hj.const_mul δ)) ?_) ?_
  · refine .of_forall fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    change _ ≤ δ * ((i : ℝ) - 1) ^ 2 + δ * (i : ℝ) ^ (2 + η)
    rcases lt_or_ge i N with h | h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hn i h).le (sq_nonneg _)
    · exact le_add_of_nonneg_of_le (by positivity) ((mul_le_mul_of_nonneg_left
        (hb₁ i) (sq_nonneg _)).trans (hN i h))
  · simp only [Pi.add_apply]
    rw [integral_add (hi.const_mul δ) (hj.const_mul δ), integral_const_mul,
      integral_const_mul]
    change δ * offspringSecondMoment (μ (k n)) + δ * _ < ε
    calc
      _ ≤ δ * (|v| + 1) + δ * C := add_le_add
        (mul_le_mul_of_nonneg_left hv.le hδ.le)
        (mul_le_mul_of_nonneg_left (hc _).2 hδ.le)
      _ < δ * (|v| + 1 + C + 1) := by linarith
      _ = ε := div_mul_cancel₀ _ (by positivity)

end OffspringScaling

/-- The rate integral of the increment in direction `d` under a single offspring measure,
multiplied by `K²` and with the mean linear term removed. Each Bochner integral is zero if
its integrand is nonintegrable. Division by zero and a nonexistent line derivative also
give zero. -/
def offspringCorrection (μ : Measure ℕ) (K : ℝ) (f : ℝ × ℝ → ℝ) (d x : ℝ × ℝ) : ℝ :=
  K ^ 2 * (∫ i, f (x + (((i : ℝ) - 1) / K) • d) - f x ∂μ) -
    K * offspringMean μ * lineDeriv ℝ f x d

/-- With finite offspring measures satisfying `OffspringScaling`, the mean-corrected second
order term converges along any sequence of capacities tending to infinity and any sequence
of base points converging to a point of twice continuous differentiability of the bounded
test. The limit is half the limiting net second moment times the second line derivative. -/
lemma OffspringScaling.tendsto_correction {μ : ℕ → Measure ℕ} [∀ K, IsFiniteMeasure (μ K)]
    {m s v : ℝ} (hμ : OffspringScaling μ m s v) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {y : ℕ → ℝ × ℝ} {x : ℝ × ℝ} (hy : Tendsto y atTop (𝓝 x))
    {f : ℝ × ℝ → ℝ} {B : ℝ} (hb : ∀ y, |f y| ≤ B) (hf : ContDiffAt ℝ 2 f x)
    (d : ℝ × ℝ) :
    Tendsto (fun n => offspringCorrection (μ (k n)) (k n) f d (y n)) atTop
      (𝓝 (v * (lineDeriv ℝ (fun z => lineDeriv ℝ f z d) x d / 2))) := by
  let L := lineDeriv ℝ (fun z => lineDeriv ℝ f z d) x d / 2
  let a (n i : ℕ) := quadraticCoeff f d (y n) (((i : ℝ) - 1) / k n) - L
  have ha (i : ℕ) : Tendsto (fun n => a n i) atTop (𝓝 0) := by
    have hz := (tendsto_const_nhds (x := (i : ℝ) - 1)).div_atTop
      (tendsto_natCast_atTop_atTop.comp hk)
    have ht := ((tendsto_quadraticCoeff hf d).comp (hy.prodMk_nhds hz)).sub_const L
    rwa [show lineDeriv ℝ (fun z => lineDeriv ℝ f z d) x d / 2 = L from rfl, sub_self] at ht
  obtain ⟨D, hD⟩ := bounded_quadraticCoeff hf d hb
  have hb' : ∀ᶠ n in atTop, ∀ i, |a n i| ≤ D + |L| := by
    filter_upwards [hy.eventually hD] with n hn i
    exact (abs_sub _ _).trans (add_le_add_left (hn _) _)
  have ht := (hμ.weighted_error hk ha hb').add ((hμ.second.comp hk).mul_const L)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  have hn' : (k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  let g (i : ℕ) := f (y n + (((i : ℝ) - 1) / k n) • d) - f (y n)
  let A := (k n : ℝ) * lineDeriv ℝ f (y n) d
  have he (i : ℕ) : ((i : ℝ) - 1) ^ 2 * a n i =
      ((k n : ℝ) ^ 2 * g i - A * ((i : ℝ) - 1)) - ((i : ℝ) - 1) ^ 2 * L := by
    unfold a g A
    rw [jump_expansion]
    field_simp
    ring
  have ig : Integrable g (μ (k n)) := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (B + B)
      (.of_forall fun i => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  have il : Integrable (fun i : ℕ => A * ((i : ℝ) - 1)) (μ (k n)) :=
    ((hμ.integrable_offspring (k n)).sub (integrable_const (1 : ℝ))).const_mul A
  have iq := (hμ.integrable_square (k n)).mul_const L
  have ic := ig.const_mul ((k n : ℝ) ^ 2)
  simp_rw [he]
  rw [integral_sub (show Integrable (fun i : ℕ => (k n : ℝ) ^ 2 * g i -
    A * ((i : ℝ) - 1)) (μ (k n)) from ic.sub il) iq, integral_sub ic il,
    integral_const_mul, integral_const_mul,
    integral_mul_const]
  change ((k n : ℝ) ^ 2 * (∫ i, g i ∂μ (k n)) - A * offspringMean (μ (k n)) -
    offspringSecondMoment (μ (k n)) * L) + offspringSecondMoment (μ (k n)) * L = _
  rw [sub_add_cancel, offspringCorrection]
  unfold A g
  ring

end

end MathlibExt.Probability.LogisticBranching
