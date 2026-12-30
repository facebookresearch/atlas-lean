/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Moments.SubGaussian
public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Unbiased estimation of the Wasserstein gradient between two Bernoulli laws

For a Bernoulli law $P$ of parameter $p$ and a Bernoulli law $Q_\theta$ of parameter $\theta$, every
Wasserstein loss $w_q^q(P, Q_\theta)$ of order $q \ge 1$ equals $|p - \theta|$, so its derivative in
$\theta$ is $\operatorname{sign}(\theta - p)$ for $\theta \ne p$. When $p$ is known only through
samples of $P$, this derivative is a discontinuous function of $p$. For $0 < \theta < 1$, no
estimator that uses a fixed number of samples has an absolute bias bounded by some $c < 1$ over all
$p \ne \theta$. An estimator that uses a random number of samples, with finite mean, is unbiased at
every $p \ne \theta$ and has a finite variance, given by an exact series.

## Main statements

* `exists_lt_abs_integral_sub_sign`: for $0 < \theta < 1$ and every $c < 1$, every estimator from
  $m$ samples has an absolute bias above $c$ at some parameter $p \ne \theta$.
* `integral_eq_sign_of_randomized_truncation`: a randomly truncated telescoping sum of signs of
  sample means is unbiased, with an exact formula for its variance.

## References

* [M. G. Bellemare, I. Danihelka, W. Dabney, S. Mohamed, B. Lakshminarayanan, S. Hoyer and
  R. Munos, *The Cramer distance as a solution to biased Wasserstein gradients* (Section 3,
  Theorem 1, p. 4)][bellemare2017cramer] (read)
* [D. McLeish, *A general method for debiasing a Monte Carlo estimator* (Section 2,
  pp. 2–3)][mcleish2011general] (read)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped Topology ENNReal

namespace MathlibExt.Probability.BernoulliWassersteinGradient

/-! ### Estimators from a fixed number of samples -/

-- The law of `m` Bernoulli samples and of an independent seed, as a finite sum.
private theorem pi_prod_eq_sum {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] (p : unitInterval) :
    (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p).prod μ =
      ∑ x, (∏ i, bernoulliMeasure true false p {x i}) • Measure.map (Prod.mk x) μ := by
  classical
  conv_lhs => rw [← Measure.sum_smul_dirac (Measure.pi fun _ : Fin m ↦ _)]
  rw [Measure.prod_sum_left, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.prod_smul_left, Measure.dirac_prod, ← Set.univ_pi_singleton, Measure.pi_pi]

-- The mass of one value under the Bernoulli law.
private theorem toReal_bernoulliMeasure_singleton (p : unitInterval) (b : Bool) :
    (bernoulliMeasure true false p {b}).toReal = if b then (p : ℝ) else 1 - p := by
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp)
      (by simp)]
    simp
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp)
      (by simp)]
    simp

-- The mean of a function of `m` Bernoulli samples and of an independent seed.
private theorem integral_eq_sum {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] (G : (Fin m → Bool) → Ω → ℝ) (hG : ∀ x, Integrable (G x) μ)
    (p : unitInterval) :
    ∫ z, G z.1 z.2 ∂((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p).prod μ) =
      ∑ x, (∏ i, (if x i then (p : ℝ) else 1 - p)) * ∫ s, G x s ∂μ := by
  have hint : ∀ x, Integrable (fun z : (Fin m → Bool) × Ω ↦ G z.1 z.2)
      ((∏ i, bernoulliMeasure true false p {x i}) • Measure.map (Prod.mk x) μ) := fun x ↦ by
    refine Integrable.smul_measure ?_ (ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _)
    exact ((measurableEmbedding_prodMk_left x).integrable_map_iff).2 (hG x)
  rw [pi_prod_eq_sum, integral_finsetSum_measure fun x _ ↦ hint x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_smul_measure, (measurableEmbedding_prodMk_left x).integral_map, smul_eq_mul,
    ENNReal.toReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ toReal_bernoulliMeasure_singleton p (x i)

-- If some section of the estimator is not integrable, its mean is `0` at every parameter
-- strictly between `0` and `1`.
private theorem integral_eq_zero_of_not_integrable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (G : (Fin m → Bool) → Ω → ℝ) {x₀ : Fin m → Bool}
    (hx₀ : ¬ Integrable (G x₀) μ) (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∫ z, G z.1 z.2 ∂((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p).prod μ) = 0 := by
  refine integral_undef fun hint ↦ hx₀ ?_
  rw [pi_prod_eq_sum, integrable_finsetSum_measure] at hint
  have h := hint x₀ (Finset.mem_univ x₀)
  have hpos : (∏ i, bernoulliMeasure true false p {x₀ i}) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ ↦ fun h0 ↦ ?_
    have := toReal_bernoulliMeasure_singleton p (x₀ i)
    rw [h0, ENNReal.toReal_zero] at this
    rcases Bool.eq_false_or_eq_true (x₀ i) with h | h <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte] at this <;> linarith
  rw [integrable_smul_measure hpos (ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _)] at h
  exact ((measurableEmbedding_prodMk_left x₀).integrable_map_iff).1 h

/-- **No estimator from a fixed number of samples tracks the sign of $\theta - p$.**
Let $m$ be a natural number and $0 < \theta < 1$. An estimator from $m$ samples is a real function
$G(x, u)$ of the samples $x \in \{0, 1\}^m$ and of a seed $u$ drawn from an $s$-finite measure
$\mu$, independently of the samples. Its mean $\mathbb{E}_p G$ under $p \in [0, 1]$ is the
integral of $G$ for the product of $m$ Bernoulli laws of parameter $p$ (each giving mass $p$ to
$1$) with $\mu$, taken to be $0$ when $G$ is not integrable. Then for every $c < 1$ there is
$p \in [0, 1]$ with $p \ne \theta$ and
$$|\mathbb{E}_p G - \operatorname{sign}(\theta - p)| > c.$$
No measurability or integrability of $G$ is assumed: if some $G(x, \cdot)$ is not
$\mu$-integrable, then $G$ is not integrable for any $p$ strictly between $0$ and $1$, so its mean
is $0$ and its bias is $1$ there. So no estimator from $m$ samples is unbiased for
$\operatorname{sign}(\theta - p)$ at every $p \ne \theta$. The estimator $0$, whose bias is $1$ at
every $p \ne \theta$, shows that the bound $1$ cannot be improved. For a Bernoulli law $P$ of
parameter $p$ and a Bernoulli law $Q_\theta$ of parameter $\theta$, every Wasserstein loss
$w_q^q(P, Q_\theta)$ with $q \ge 1$ equals $|p - \theta|$, whose derivative in $\theta$ is
$\operatorname{sign}(\theta - p)$ for $\theta \ne p$.

Source: derived here. Background: [M. G. Bellemare, I. Danihelka, W. Dabney, S. Mohamed,
B. Lakshminarayanan, S. Hoyer and R. Munos, *The Cramer distance as a solution to biased
Wasserstein gradients* (Section 3, Theorem 1, p. 4, and its proof, Appendix A.2,
pp. 11–12)][bellemare2017cramer] (read: arXiv:1705.10743v1), who use the identity of the
Wasserstein losses and show that the gradient of the loss of the empirical law of $m$ samples has
bias at least $2e^{-2}$ at one pair of parameters for every $m$; after their theorem, the existence
of an unbiased procedure is left open. -/
theorem exists_lt_abs_integral_sub_sign {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] (G : (Fin m → Bool) → Ω → ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {c : ℝ}
    (hc : c < 1) :
    ∃ p : unitInterval, (p : ℝ) ≠ θ ∧
      c < |∫ z, G z.1 z.2 ∂((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p).prod μ) -
        Real.sign (θ - p)| := by
  classical
  by_cases hG : ∀ x, Integrable (G x) μ
  swap
  · -- a non-integrable section: the mean is `0` and the bias is `1`
    push Not at hG
    obtain ⟨x₀, hx₀⟩ := hG
    refine ⟨⟨θ / 2, by linarith, by linarith⟩, fun h ↦ by simp at h; linarith, ?_⟩
    rw [integral_eq_zero_of_not_integrable μ G hx₀ _ (by simp; linarith) (by simp; linarith),
      zero_sub, abs_neg, Real.sign_of_pos (by simp; linarith), abs_one]
    exact hc
  by_contra hcon
  push Not at hcon
  -- the mean is a polynomial in `p`
  set f : ℝ → ℝ := fun q ↦ ∑ x : Fin m → Bool,
    (∏ i, (if x i then q else 1 - q)) * ∫ s, G x s ∂μ with hf
  have hfc : Continuous f := by
    refine continuous_finsetSum _ fun x _ ↦ ?_
    refine (continuous_finsetProd _ fun i _ ↦ ?_).mul continuous_const
    by_cases h : x i
    · simp only [h, ↓reduceIte]
      exact continuous_id
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact continuous_const.sub continuous_id
  have hbias : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → q ≠ θ → |f q - Real.sign (θ - q)| ≤ c := by
    intro q hq0 hq1 hqθ
    have h := hcon ⟨q, hq0, hq1⟩ hqθ
    rwa [integral_eq_sum μ G hG] at h
  -- from the left the mean is at least `1 - c`, from the right at most `c - 1`
  have hleft : 1 - c ≤ f θ := by
    have hlim : Tendsto f (𝓝[<] θ) (𝓝 (f θ)) := (hfc.tendsto θ).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hθ0] with q hq
    have h := hbias q hq.1.le (by linarith [hq.2]) hq.2.ne
    rw [Real.sign_of_pos (by linarith [hq.2])] at h
    linarith [neg_abs_le (f q - 1)]
  have hright : f θ ≤ c - 1 := by
    have hlim : Tendsto f (𝓝[>] θ) (𝓝 (f θ)) := (hfc.tendsto θ).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hθ1] with q hq
    have h := hbias q (by linarith [hq.1]) hq.2.le hq.1.ne'
    rw [Real.sign_of_neg (by linarith [hq.1])] at h
    linarith [le_abs_self (f q - -1)]
  linarith

/-! ### A random number of samples -/

-- The sign function is measurable.
private theorem measurable_sign : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ ↦ if r < 0 then -1 else if 0 < r then 1 else 0 := by
    funext r
    rfl
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

-- Hoeffding's bound for the sign of the deviation of the mean of `m` Bernoulli samples.
private theorem measureReal_sign_ne_le {p θ : ℝ} (X : ℕ → Ω → ℝ)
    (hXm : ∀ i, Measurable (X i)) (hX01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hXp : ∀ i, P.real {ω | X i ω = 1} = p) (hind : iIndepFun X P) (hpθ : p ≠ θ) {m : ℕ}
    (hm : 0 < m) :
    P.real {ω | Real.sign (θ - (∑ i ∈ range m, X i ω) / m) ≠ Real.sign (θ - p)} ≤
      Real.exp (-(2 * m * (p - θ) ^ 2)) := by
  have := hind.isProbabilityMeasure
  -- the mean of one sample is `p`
  have hEX : ∀ i, ∫ ω, X i ω ∂P = p := fun i ↦ by
    have hs : MeasurableSet {ω | X i ω = 1} := hXm i (measurableSet_singleton 1)
    have : X i = {ω | X i ω = 1}.indicator 1 := by
      funext ω
      rcases hX01 i ω with h | h
      · rw [Set.indicator_of_notMem (by simp [h]), h]
      · rw [Set.indicator_of_mem (by simp [h]), h, Pi.one_apply]
    rw [this, integral_indicator_one hs, hXp i]
  -- the first `m` samples
  set Z : Fin m → Ω → ℝ := fun i ↦ X i with hZ
  have hZind : iIndepFun Z P := hind.precomp Fin.val_injective
  have hZm : ∀ i, AEMeasurable (Z i) P := fun i ↦ (hXm i).aemeasurable
  have hZ01 : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    Eventually.of_forall fun ω ↦ by
      rcases hX01 i ω with h | h <;> simp only [hZ, h, Set.mem_Icc] <;> norm_num
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hdev : ∀ ω, (1 / m : ℝ) * ∑ i, Z i ω - (1 / m : ℝ) * ∑ i, P[Z i] =
      (∑ i ∈ range m, X i ω) / m - p := fun ω ↦ by
    simp only [hZ, hEX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ X i ω)]
    field_simp
  have hexp :
      Real.exp (-2 * m * |p - θ| ^ 2 / (1 - 0) ^ 2) = Real.exp (-(2 * m * (p - θ) ^ 2)) := by
    rw [sq_abs]
    ring_nf
  rcases lt_or_gt_of_ne hpθ with hlt | hgt
  · -- `p < θ`: an error means that the mean is at least `θ`
    have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le hZind hZm hZ01
      (abs_nonneg (p - θ))
    rw [hexp] at hH
    refine le_trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)) hH
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.sign_of_pos (sub_pos.2 hlt)] at hω
    have h1 : θ ≤ (∑ i ∈ range m, X i ω) / m := by
      by_contra h
      exact hω (Real.sign_of_pos (by linarith))
    rw [hdev, abs_of_neg (sub_neg.2 hlt)]
    linarith
  · -- `θ < p`: an error means that the mean is at most `θ`
    have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le hZind hZm
      hZ01 (abs_nonneg (p - θ))
    rw [hexp] at hH
    refine le_trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)) hH
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.sign_of_neg (sub_neg.2 hgt)] at hω
    have h1 : (∑ i ∈ range m, X i ω) / m ≤ θ := by
      by_contra h
      exact hω (Real.sign_of_neg (by linarith))
    rw [hdev, abs_of_pos (sub_pos.2 hgt)]
    linarith

-- A difference of two variables with values in `[-1, 1]` that equal a common `s` outside events
-- of small probability.
private theorem integral_abs_sub_le [IsProbabilityMeasure P] {a b : Ω → ℝ} (ha : Measurable a)
    (hb : Measurable b) (ha1 : ∀ ω, |a ω| ≤ 1) (hb1 : ∀ ω, |b ω| ≤ 1) (s : ℝ) :
    ∫ ω, |a ω - b ω| ∂P ≤ 2 * P.real {ω | a ω ≠ s} + 2 * P.real {ω | b ω ≠ s} := by
  have hA : MeasurableSet {ω | a ω ≠ s} := (ha (measurableSet_singleton s)).compl
  have hB : MeasurableSet {ω | b ω ≠ s} := (hb (measurableSet_singleton s)).compl
  have hpt : ∀ ω, |a ω - b ω| ≤
      2 * {ω | a ω ≠ s}.indicator 1 ω + 2 * {ω | b ω ≠ s}.indicator 1 ω := by
    intro ω
    by_cases h1 : a ω = s
    · by_cases h2 : b ω = s
      · rw [h1, h2, sub_self, abs_zero]
        have := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω (s := {ω | a ω ≠ s})
          (f := (1 : Ω → ℝ))
        have := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω (s := {ω | b ω ≠ s})
          (f := (1 : Ω → ℝ))
        linarith
      · rw [Set.indicator_of_mem (show ω ∈ {ω | b ω ≠ s} from h2), Pi.one_apply]
        have := abs_sub (a ω) (b ω)
        have := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω (s := {ω | a ω ≠ s})
          (f := (1 : Ω → ℝ))
        linarith [ha1 ω, hb1 ω]
    · rw [Set.indicator_of_mem (show ω ∈ {ω | a ω ≠ s} from h1), Pi.one_apply]
      have := abs_sub (a ω) (b ω)
      have := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω (s := {ω | b ω ≠ s})
        (f := (1 : Ω → ℝ))
      linarith [ha1 ω, hb1 ω]
  have hiA : Integrable ({ω | a ω ≠ s}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hA
  have hiB : Integrable ({ω | b ω ≠ s}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hB
  calc ∫ ω, |a ω - b ω| ∂P
      ≤ ∫ ω, (2 * {ω | a ω ≠ s}.indicator 1 ω + 2 * {ω | b ω ≠ s}.indicator 1 ω) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ abs_nonneg _)
          ((hiA.const_mul 2).add (hiB.const_mul 2)) (Eventually.of_forall hpt)
    _ = 2 * P.real {ω | a ω ≠ s} + 2 * P.real {ω | b ω ≠ s} := by
        rw [integral_add (hiA.const_mul 2) (hiB.const_mul 2), integral_const_mul,
          integral_const_mul, integral_indicator_one hA, integral_indicator_one hB]

-- The indicator of an event of the stopping index times a function of the samples.
private theorem integral_ite_mul {X : ℕ → Ω → ℝ}
    (hXm : ∀ i, Measurable (X i)) {N : Ω → ℕ} (hNm : Measurable N)
    (hNX : IndepFun N (fun ω i ↦ X i ω) P) (q : ℕ → Prop) [DecidablePred q]
    {ψ : (ℕ → ℝ) → ℝ} (hψ : Measurable ψ) :
    ∫ ω, (if q (N ω) then 1 else 0) * ψ (fun i ↦ X i ω) ∂P =
      P.real {ω | q (N ω)} * ∫ ω, ψ (fun i ↦ X i ω) ∂P := by
  have hXseq : Measurable fun ω i ↦ X i ω := Measurable.of_eval hXm
  have hind := hNX.comp (φ := fun n : ℕ ↦ if q n then (1 : ℝ) else 0) (ψ := ψ)
    (measurable_of_countable _) hψ
  have h := hind.integral_mul_eq_mul_integral
    ((measurable_of_countable (fun n : ℕ ↦ if q n then (1 : ℝ) else 0)).comp
      hNm).aestronglyMeasurable (hψ.comp hXseq).aestronglyMeasurable
  have hs : MeasurableSet {ω | q (N ω)} := hNm (MeasurableSet.of_discrete (s := {n | q n}))
  have hind1 : ∫ ω, (if q (N ω) then (1 : ℝ) else 0) ∂P = P.real {ω | q (N ω)} := by
    rw [← integral_indicator_one hs]
    congr 1
    funext ω
    by_cases h : q (N ω)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | q (N ω)} from h), Pi.one_apply]
      simp only [h, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | q (N ω)} from h)]
      simp only [h, ↓reduceIte]
  rw [← hind1]
  exact h

-- The square of a bounded measurable function is integrable.
private theorem integrable_sq_of_abs_le [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) : Integrable (fun ω ↦ f ω ^ 2) P :=
  (MemLp.of_bound (hf.pow_const 2).aestronglyMeasurable (C ^ 2)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2)).integrable le_rfl

-- A geometric factor is beaten by a doubly exponential decay.
private theorem summable_pow_mul_exp {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Summable fun n : ℕ ↦ c ^ n * Real.exp (-(2 ^ n * d)) := by
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
    (Eventually.of_forall fun n ↦ by positivity) ?_
  have hlim : Tendsto (fun n : ℕ ↦ c * Real.exp (-(2 ^ n * d))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 ^ n * d) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hd
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul c
  refine hlim.congr fun n ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have e : Real.exp (-(2 ^ (n + 1) * d)) = Real.exp (-(2 ^ n * d)) * Real.exp (-(2 ^ n * d)) := by
    rw [← Real.exp_add, pow_succ]
    ring_nf
  rw [e, pow_succ]
  field_simp

-- The series of `exp (-2 ^ (n + 1) d) / (r ^ k) ^ (n + 1)` converges.
private theorem summable_exp_div_pow {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (k : ℕ) :
    Summable fun n : ℕ ↦ Real.exp (-(2 ^ (n + 1) * d)) / (r ^ k) ^ (n + 1) := by
  have h := (summable_pow_mul_exp (c := (r ^ k)⁻¹) (d := 2 * d) (by positivity)
    (by positivity)).mul_left (r ^ k)⁻¹
  refine h.congr fun n ↦ ?_
  rw [show (2 : ℝ) ^ n * (2 * d) = 2 ^ (n + 1) * d by ring, pow_succ (r ^ k) n, inv_pow]
  have : 0 < r ^ k := pow_pos hr k
  field_simp

-- Summation by parts for the randomly truncated sum.
private theorem telescope_eq {r : ℝ} (hr : r ≠ 0) (s : ℝ) (x : ℕ → ℝ) (m : ℕ) :
    x 0 + ∑ n ∈ Icc 1 m, (x n - x (n - 1)) / r ^ n - s =
      (x m - s) / r ^ m - (1 - r) * ∑ n ∈ range m, (x n - s) / r ^ (n + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, Nat.add_sub_cancel]
    have hrm : r ^ m ≠ 0 := pow_ne_zero m hr
    have e : x 0 + (∑ n ∈ Icc 1 m, (x n - x (n - 1)) / r ^ n + (x (m + 1) - x m) / r ^ (m + 1))
        - s = (x 0 + ∑ n ∈ Icc 1 m, (x n - x (n - 1)) / r ^ n - s) +
          (x (m + 1) - x m) / r ^ (m + 1) := by ring
    rw [e, ih]
    field_simp
    ring

-- The energy identity behind the variance of the randomly truncated sum.
private theorem energy_eq {r : ℝ} (hr : r ≠ 0) (s : ℝ) (x : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ range M, (1 - r) * r ^ m * (x 0 + ∑ n ∈ Icc 1 m, (x n - x (n - 1)) / r ^ n - s) ^ 2 +
      r ^ M * ((1 - r) * ∑ n ∈ range M, (x n - s) / r ^ (n + 1)) ^ 2 =
      (1 - r) * ∑ m ∈ range M, (x m - s) ^ 2 / r ^ (m + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, telescope_eq hr]
    set b := ∑ n ∈ range M, (x n - s) / r ^ (n + 1)
    have hrM : r ^ M ≠ 0 := pow_ne_zero M hr
    have key : (1 - r) * r ^ M * ((x M - s) / r ^ M - (1 - r) * b) ^ 2 +
        r ^ (M + 1) * ((1 - r) * (b + (x M - s) / r ^ (M + 1))) ^ 2 =
        r ^ M * ((1 - r) * b) ^ 2 + (1 - r) * ((x M - s) ^ 2 / r ^ (M + 1)) := by
      field_simp
      ring
    linear_combination ih + key

-- The sign function takes values in `[-1, 1]`.
private theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

/-- **A random number of samples gives an unbiased estimator of the sign of $\theta - p$.**
Let $X_0, X_1, \dots$ be independent samples with values in $\{0, 1\}$ and $P(X_i = 1) = p$, and
let $N$ be a random natural number, independent of the samples, with $P(N \ge n) = r^n$ for every
$n$, where $r > 0$. Let
$S_n = \operatorname{sign}(\theta - (X_0 + \dots + X_{2^n - 1})/2^n)$, with
$\operatorname{sign} 0 = 0$, let $s = \operatorname{sign}(\theta - p)$, and let
$$G = S_0 + \sum_{n = 1}^{N} \frac{S_n - S_{n - 1}}{r^n},$$
an estimator that uses the $2^N$ samples $X_0, \dots, X_{2^N - 1}$. If $p \ne \theta$, its
variance is the convergent series
$$\mathbb{E}[(G - s)^2] = (1 - r) \sum_{n \ge 0} \frac{\mathbb{E}[(S_n - s)^2]}{r^{n + 1}}.$$
More precisely:

1. if $r < 1/2$, the expected number of samples is $\mathbb{E}[2^N] = (1 - r)/(1 - 2r)$;
2. if $p \ne \theta$, then $G$ is integrable and $\mathbb{E}[G] = s$;
3. if $p \ne \theta$, then $G$ is square integrable and its variance is given by the series above;
4. if $p \ne \theta$, then the variance is at most
   $4 (1 - r) \sum_{n \ge 0} e^{-2^{n + 1} (p - \theta)^2} / r^{n + 1}$, a convergent series, and
   at least $(1 - r) P(S_n \ne s) / r^{n + 1}$ for every $n$.

Source: [D. McLeish, *A general method for debiasing a Monte Carlo estimator* (Section 2,
equations (1)–(3), pp. 2–3)][mcleish2011general] (read: arXiv:1005.2228v2), where
$x_0 + \sum_{n = 1}^{N} (X_n - X_{n - 1})/P(N \ge n)$, for a sequence $X_n$ whose means converge
to $x_\infty$ and an independent $N$, is an unbiased estimator of the limit when it is integrable
and the sum and the expectation can be exchanged, and its variance is computed, assuming that
$\mathbb{E}[(X_n - x_\infty)^2]$ tends to $0$ and exchanging sums and expectations; for
$P(N \ge n) = r^n$ his equation (3) is the series above in another arrangement. Derived here: the
four items for the signs $S_n$, with Hoeffding's inequality
$P(S_n \ne s) \le e^{-2^{n + 1} (p - \theta)^2}$ and the exchanges of sums and expectations
justified. -/
theorem integral_eq_sign_of_randomized_truncation {r p θ : ℝ}
    (hr0 : 0 < r) (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i))
    (hX01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hXp : ∀ i, P.real {ω | X i ω = 1} = p)
    (hind : iIndepFun X P) (N : Ω → ℕ) (hNm : Measurable N)
    (hNlaw : ∀ n, P.real {ω | n ≤ N ω} = r ^ n) (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    let S : ℕ → Ω → ℝ := fun n ω ↦ Real.sign (θ - (∑ i ∈ range (2 ^ n), X i ω) / 2 ^ n)
    let G : Ω → ℝ := fun ω ↦ S 0 ω + ∑ n ∈ Icc 1 (N ω), (S n ω - S (n - 1) ω) / r ^ n
    (r < 1 / 2 → ∫⁻ ω, 2 ^ N ω ∂P = ENNReal.ofReal ((1 - r) / (1 - 2 * r))) ∧
    (p ≠ θ → Integrable G P ∧ ∫ ω, G ω ∂P = Real.sign (θ - p) ∧ MemLp G 2 P ∧
      Summable (fun n : ℕ ↦ (∫ ω, (S n ω - Real.sign (θ - p)) ^ 2 ∂P) / r ^ (n + 1)) ∧
      ∫ ω, (G ω - Real.sign (θ - p)) ^ 2 ∂P =
        (1 - r) * ∑' n : ℕ, (∫ ω, (S n ω - Real.sign (θ - p)) ^ 2 ∂P) / r ^ (n + 1) ∧
      Summable (fun n : ℕ ↦ Real.exp (-(2 ^ (n + 1) * (p - θ) ^ 2)) / r ^ (n + 1)) ∧
      ∫ ω, (G ω - Real.sign (θ - p)) ^ 2 ∂P ≤
        4 * (1 - r) * ∑' n : ℕ, Real.exp (-(2 ^ (n + 1) * (p - θ) ^ 2)) / r ^ (n + 1) ∧
      ∀ n, (1 - r) * P.real {ω | S n ω ≠ Real.sign (θ - p)} / r ^ (n + 1) ≤
        ∫ ω, (G ω - Real.sign (θ - p)) ^ 2 ∂P) := by
  intro S G
  have := hind.isProbabilityMeasure
  -- the law of `N`
  have hNeq : ∀ n, P.real {ω | N ω = n} = r ^ n * (1 - r) := fun n ↦ by
    have hset : {ω | N ω = n} = {ω | n ≤ N ω} \ {ω | n + 1 ≤ N ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      omega
    have hsub : {ω | n + 1 ≤ N ω} ⊆ {ω | n ≤ N ω} := fun ω (hω : n + 1 ≤ N ω) ↦
      (show n ≤ N ω from (Nat.le_succ n).trans hω)
    have hmeas : MeasurableSet {ω | n + 1 ≤ N ω} := hNm (measurableSet_Ici (a := n + 1))
    have hdiff := measureReal_sdiff (μ := P) hsub hmeas
    rw [hset, hdiff, hNlaw, hNlaw]
    ring
  have hr1 : r ≤ 1 := by
    have h := hNlaw 1
    rw [pow_one] at h
    rw [← h]
    exact measureReal_le_one
  refine ⟨fun hr ↦ ?_, fun hpθ ↦ ?_⟩
  · -- the expected number of samples
    have hmap : ∫⁻ ω, (2 : ℝ≥0∞) ^ N ω ∂P = ∑' n : ℕ, 2 ^ n * P {ω | N ω = n} := by
      rw [← lintegral_map (f := fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n) (measurable_of_countable _) hNm,
        lintegral_countable']
      refine tsum_congr fun n ↦ ?_
      rw [Measure.map_apply hNm (measurableSet_singleton n)]
      rfl
    have hpt : ∀ n : ℕ, (2 : ℝ≥0∞) ^ n * P {ω | N ω = n} =
        ENNReal.ofReal ((2 * r) ^ n * (1 - r)) := by
      intro n
      rw [← ofReal_measureReal, hNeq n, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity), mul_pow]
      congr 1
      ring
    rw [hmap, tsum_congr hpt, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg
      (pow_nonneg (by linarith) n) (by linarith)) ((summable_geometric_of_lt_one (by linarith)
        (by linarith)).mul_right _), tsum_mul_right, tsum_geometric_of_lt_one (by linarith)
        (by linarith)]
    congr 1
    field_simp
  -- notation
  set s := Real.sign (θ - p) with hs
  set d := (p - θ) ^ 2 with hd
  have hd0 : 0 < d := by
    rw [hd]
    exact pow_pos (abs_pos.2 (sub_ne_zero.2 hpθ)) 2 |>.trans_eq (sq_abs _)
  have hSm : ∀ n, Measurable (S n) := fun n ↦ measurable_sign.comp (measurable_const.sub
    ((Finset.measurable_sum _ fun i _ ↦ hXm i).div_const _))
  have hS1 : ∀ n ω, |S n ω| ≤ 1 := fun n ω ↦ abs_sign_le_one _
  have hs1 : |s| ≤ 1 := abs_sign_le_one _
  -- Hoeffding
  have herr : ∀ n, P.real {ω | S n ω ≠ s} ≤ Real.exp (-(2 * 2 ^ n * d)) := by
    intro n
    have h := measureReal_sign_ne_le X hXm hX01 hXp hind hpθ (m := 2 ^ n) (by positivity)
    push_cast at h
    exact h
  -- the differences
  have hdiff1 : ∀ n, ∫ ω, |S (n + 1) ω - S n ω| ∂P ≤ 4 * Real.exp (-(2 ^ (n + 1) * d)) := by
    intro n
    refine (integral_abs_sub_le (hSm (n + 1)) (hSm n) (hS1 (n + 1)) (hS1 n) s).trans ?_
    have h1 := herr (n + 1)
    have h2 := herr n
    have e1 : Real.exp (-(2 * 2 ^ (n + 1) * d)) ≤ Real.exp (-(2 ^ (n + 1) * d)) :=
      Real.exp_le_exp.2 (by nlinarith [pow_pos (two_pos (α := ℝ)) (n + 1)])
    have e2 : Real.exp (-(2 * 2 ^ n * d)) = Real.exp (-(2 ^ (n + 1) * d)) := by
      rw [pow_succ]
      ring_nf
    linarith
  -- the terms of the series, and the same functions of the sample sequence
  set T : ℕ → Ω → ℝ := fun n ω ↦
    (if n + 1 ≤ N ω then 1 else 0) * ((S (n + 1) ω - S n ω) / r ^ (n + 1)) with hT
  have hsignm : ∀ k, Measurable fun x : ℕ → ℝ ↦
      Real.sign (θ - (∑ i ∈ range (2 ^ k), x i) / 2 ^ k) := fun k ↦
    measurable_sign.comp (measurable_const.sub
      ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).div_const _))
  have hrpos : ∀ n : ℕ, 0 < r ^ n := fun n ↦ pow_pos hr0 n
  have hTm : ∀ n, Measurable (T n) := fun n ↦
    ((measurable_of_countable (fun k : ℕ ↦ if n + 1 ≤ k then (1 : ℝ) else 0)).comp hNm).mul
      (((hSm (n + 1)).sub (hSm n)).div_const _)
  have hite : ∀ n ω, (if n + 1 ≤ N ω then (1 : ℝ) else 0) = 0 ∨
      (if n + 1 ≤ N ω then (1 : ℝ) else 0) = 1 := fun n ω ↦ by
    by_cases h : n + 1 ≤ N ω <;> simp [h]
  have hTabs_pt : ∀ n ω, |T n ω| = (if n + 1 ≤ N ω then 1 else 0) *
      (|S (n + 1) ω - S n ω| / r ^ (n + 1)) := fun n ω ↦ by
    simp only [hT]
    rcases hite n ω with h | h <;> rw [h]
    · simp
    · rw [one_mul, one_mul, abs_div, abs_of_pos (hrpos (n + 1))]
  have hTint : ∀ n, Integrable (T n) P := fun n ↦
    (MemLp.of_bound (hTm n).aestronglyMeasurable (2 / r ^ (n + 1))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, hTabs_pt]
        have h2 : |S (n + 1) ω - S n ω| ≤ 2 := by
          linarith [abs_sub (S (n + 1) ω) (S n ω), hS1 (n + 1) ω, hS1 n ω]
        rcases hite n ω with h | h <;> rw [h]
        · simp only [zero_mul]
          positivity
        · rw [one_mul]
          exact div_le_div_of_nonneg_right h2 (hrpos (n + 1)).le)).integrable le_rfl
  have hfac : ∀ n {φ : (ℕ → ℝ) → ℝ}, Measurable φ →
      ∫ ω, (if n + 1 ≤ N ω then 1 else 0) * φ (fun i ↦ X i ω) ∂P =
        r ^ (n + 1) * ∫ ω, φ (fun i ↦ X i ω) ∂P := fun n φ hφ ↦ by
    have h := integral_ite_mul hXm hNm hNX (fun k ↦ n + 1 ≤ k) hφ
    beta_reduce at h
    rw [h, hNlaw]
  have hTnorm : ∀ n, ∫ ω, ‖T n ω‖ ∂P = ∫ ω, |S (n + 1) ω - S n ω| ∂P := fun n ↦ by
    have h := hfac n (φ := fun x ↦ |Real.sign (θ - (∑ i ∈ range (2 ^ (n + 1)), x i) /
      2 ^ (n + 1)) - Real.sign (θ - (∑ i ∈ range (2 ^ n), x i) / 2 ^ n)| / r ^ (n + 1))
      (((hsignm (n + 1)).sub (hsignm n)).norm.div_const _)
    simp only [Real.norm_eq_abs, hTabs_pt]
    rw [h, integral_div, mul_div_cancel₀ _ (hrpos (n + 1)).ne']
  have hTint_eq : ∀ n, ∫ ω, T n ω ∂P = ∫ ω, S (n + 1) ω ∂P - ∫ ω, S n ω ∂P := fun n ↦ by
    have h := hfac n (φ := fun x ↦ (Real.sign (θ - (∑ i ∈ range (2 ^ (n + 1)), x i) /
      2 ^ (n + 1)) - Real.sign (θ - (∑ i ∈ range (2 ^ n), x i) / 2 ^ n)) / r ^ (n + 1))
      (((hsignm (n + 1)).sub (hsignm n)).div_const _)
    have hSint : ∀ k, Integrable (S k) P := fun k ↦
      (MemLp.of_bound (hSm k).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hS1 k ω)).integrable le_rfl
    simp only [hT]
    rw [h, integral_div, mul_div_cancel₀ _ (hrpos (n + 1)).ne',
      integral_sub (hSint (n + 1)) (hSint n)]
  -- `G` is `S 0` plus the terms of index below `N`
  have hTzero : ∀ n ω, N ω ≤ n → T n ω = 0 := fun n ω h ↦ by
    simp only [hT]
    have h' : ¬ (n + 1 ≤ N ω) := by omega
    simp only [h', ↓reduceIte, zero_mul]
  have hGT : ∀ ω, G ω = S 0 ω + ∑ n ∈ range (N ω), T n ω := fun ω ↦ by
    simp only [G]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : n + 1 ≤ N ω := Finset.mem_range.1 hn
    simp only [hT, hn', ↓reduceIte, one_mul]
    rw [add_comm 1 n, Nat.add_sub_cancel]
  set GK : ℕ → Ω → ℝ := fun K ω ↦ S 0 ω + ∑ n ∈ range K, T n ω with hGK
  have hGK_eq : ∀ ω K, N ω ≤ K → GK K ω = G ω := fun ω K hK ↦ by
    rw [hGT, hGK]
    refine congrArg (S 0 ω + ·) (Finset.sum_subset (f := fun n ↦ T n ω)
      (Finset.range_subset_range.2 hK) fun n _ hn ↦ ?_).symm
    exact hTzero n ω (by simpa using hn)
  have hGK_lim : ∀ ω, Tendsto (fun K ↦ GK K ω) atTop (𝓝 (G ω)) := fun ω ↦
    tendsto_atTop_of_eventually_const fun K hK ↦ hGK_eq ω K hK
  have hGKm : ∀ K, Measurable (GK K) := fun K ↦
    (hSm 0).add (Finset.measurable_sum _ fun n _ ↦ hTm n)
  have hGm : Measurable G := measurable_of_tendsto_metrizable hGKm (tendsto_pi_nhds.2 hGK_lim)
  have hGtsum : ∀ ω, G ω = S 0 ω + ∑' n, T n ω := fun ω ↦ by
    rw [hGT, tsum_eq_sum (s := range (N ω)) (f := fun n ↦ T n ω)
      fun n hn ↦ hTzero n ω (by simpa using hn)]
  -- the series of the means
  have hq : Real.exp (-d) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hexp_le : ∀ n : ℕ, Real.exp (-(2 ^ (n + 1) * d)) ≤ Real.exp (-d) * Real.exp (-d) ^ n :=
    fun n ↦ by
    rw [← pow_succ', ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
    nlinarith
  have hsumT : Summable fun n ↦ ∫ ω, ‖T n ω‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun ω ↦ norm_nonneg _)
      (fun n ↦ (hTnorm n).le.trans ((hdiff1 n).trans (mul_le_mul_of_nonneg_left (hexp_le n)
        (by norm_num)))) ?_
    exact ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left _).mul_left _
  have hhas := hasSum_integral_of_summable_integral_norm hTint hsumT
  have hSint : ∀ k, Integrable (S k) P := fun k ↦
    (MemLp.of_bound (hSm k).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hS1 k ω)).integrable le_rfl
  have hSlim : Tendsto (fun K ↦ ∫ ω, S K ω ∂P) atTop (𝓝 s) := by
    have hb : ∀ K, |∫ ω, S K ω ∂P - s| ≤ 2 * Real.exp (-(2 * 2 ^ K * d)) := fun K ↦ by
      have h := integral_abs_sub_le (P := P) (hSm K) (measurable_const (a := s)) (hS1 K)
        (fun _ ↦ hs1) s
      have hempty : P.real {_ω : Ω | s ≠ s} = 0 := by simp
      rw [hempty, mul_zero, add_zero] at h
      calc |∫ ω, S K ω ∂P - s| = |∫ ω, (S K ω - s) ∂P| := by
            rw [integral_sub (hSint K) (integrable_const s), integral_const, probReal_univ,
              one_smul]
        _ ≤ ∫ ω, |S K ω - s| ∂P := abs_integral_le_integral_abs
        _ ≤ 2 * P.real {ω | S K ω ≠ s} := h
        _ ≤ 2 * Real.exp (-(2 * 2 ^ K * d)) := by linarith [herr K]
    have hlim0 : Tendsto (fun K : ℕ ↦ 2 * Real.exp (-(2 * 2 ^ K * d))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ ↦ 2 * 2 ^ K * d) atTop atTop :=
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop two_pos).atTop_mul_const
          hd0
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun K ↦ norm_nonneg _) (fun K ↦ by rw [Real.norm_eq_abs]; exact hb K)
      hlim0
  have hsumint : ∫ ω, ∑' n, T n ω ∂P = s - ∫ ω, S 0 ω ∂P := by
    have h1 := hhas.tendsto_sum_nat
    have h2 : Tendsto (fun K ↦ ∑ n ∈ range K, ∫ ω, T n ω ∂P) atTop (𝓝 (s - ∫ ω, S 0 ω ∂P)) := by
      simp only [hTint_eq, Finset.sum_range_sub (fun k ↦ ∫ ω, S k ω ∂P)]
      exact hSlim.sub_const _
    exact tendsto_nhds_unique h1 h2
  -- the variance: notation and bounds
  have hr1' : 0 ≤ 1 - r := by linarith
  have hs_cases : s = 1 ∨ s = -1 := by
    rcases Real.sign_apply_eq_of_ne_zero (θ - p) (sub_ne_zero.2 hpθ.symm) with h | h
    · exact Or.inr h
    · exact Or.inl h
  set D : ℕ → Ω → ℝ := fun m ω ↦ S 0 ω + ∑ n ∈ Icc 1 m, (S n ω - S (n - 1) ω) / r ^ n - s
    with hD
  set B : ℕ → Ω → ℝ := fun M ω ↦ (1 - r) * ∑ n ∈ range M, (S n ω - s) / r ^ (n + 1) with hB
  have he2 : ∀ n ω, |S n ω - s| ≤ 2 := fun n ω ↦ by
    linarith [abs_sub (S n ω) s, hS1 n ω, hs1]
  have hDm : ∀ m, Measurable (D m) := fun m ↦
    ((hSm 0).add (Finset.measurable_sum _ fun n _ ↦ ((hSm n).sub (hSm (n - 1))).div_const _)).sub
      measurable_const
  have hBm : ∀ M, Measurable (B M) := fun M ↦
    (Finset.measurable_sum _ fun n _ ↦ ((hSm n).sub measurable_const).div_const _).const_mul _
  have hDb : ∀ m ω, |D m ω| ≤ 2 + ∑ n ∈ Icc 1 m, 2 / r ^ n := fun m ω ↦ by
    have h1 : |∑ n ∈ Icc 1 m, (S n ω - S (n - 1) ω) / r ^ n| ≤ ∑ n ∈ Icc 1 m, 2 / r ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [abs_div, abs_of_pos (hrpos n)]
      have hle : |S n ω - S (n - 1) ω| ≤ 2 := by
        linarith [abs_sub (S n ω) (S (n - 1) ω), hS1 n ω, hS1 (n - 1) ω]
      exact div_le_div_of_nonneg_right hle (hrpos n).le
    have e : D m ω = (S 0 ω - s) + ∑ n ∈ Icc 1 m, (S n ω - S (n - 1) ω) / r ^ n := by
      simp only [hD]
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (he2 0 ω) h1)
  have hBb : ∀ M ω, |B M ω| ≤ (1 - r) * ∑ n ∈ range M, 2 / r ^ (n + 1) := fun M ω ↦ by
    simp only [hB]
    rw [abs_mul, abs_of_nonneg hr1']
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun n _ ↦ ?_)) hr1'
    rw [abs_div, abs_of_pos (hrpos (n + 1))]
    exact div_le_div_of_nonneg_right (he2 n ω) (hrpos (n + 1)).le
  have hDsq : ∀ m, Integrable (fun ω ↦ D m ω ^ 2) P := fun m ↦
    integrable_sq_of_abs_le (hDm m) (hDb m)
  have hBsq : ∀ M, Integrable (fun ω ↦ B M ω ^ 2) P := fun M ↦
    integrable_sq_of_abs_le (hBm M) (hBb M)
  have hesq : ∀ n, Integrable (fun ω ↦ (S n ω - s) ^ 2) P := fun n ↦
    integrable_sq_of_abs_le ((hSm n).sub measurable_const) (he2 n)
  -- the error of one level
  have hmS : ∀ n, MeasurableSet {ω | S n ω ≠ s} := fun n ↦
    ((hSm n) (measurableSet_singleton s)).compl
  have hind_err : ∀ n, Integrable ({ω | S n ω ≠ s}.indicator (1 : Ω → ℝ)) P := fun n ↦
    (integrable_const (1 : ℝ)).indicator (hmS n)
  have he_up : ∀ n, ∫ ω, (S n ω - s) ^ 2 ∂P ≤ 4 * Real.exp (-(2 ^ (n + 1) * d)) := fun n ↦ by
    have hpt : ∀ ω, (S n ω - s) ^ 2 ≤ 4 * {ω | S n ω ≠ s}.indicator (1 : Ω → ℝ) ω := fun ω ↦ by
      by_cases h : S n ω = s
      · rw [Set.indicator_of_notMem (by simp [h]), h, sub_self]
        norm_num
      · rw [Set.indicator_of_mem (show ω ∈ {ω | S n ω ≠ s} from h), Pi.one_apply, mul_one,
          ← sq_abs]
        have := he2 n ω
        nlinarith [abs_nonneg (S n ω - s)]
    calc ∫ ω, (S n ω - s) ^ 2 ∂P ≤ ∫ ω, 4 * {ω | S n ω ≠ s}.indicator (1 : Ω → ℝ) ω ∂P :=
          integral_mono (hesq n) ((hind_err n).const_mul 4) hpt
      _ = 4 * P.real {ω | S n ω ≠ s} := by
          rw [integral_const_mul, integral_indicator_one (hmS n)]
      _ ≤ 4 * Real.exp (-(2 ^ (n + 1) * d)) := by
          have h := herr n
          rw [show (2 : ℝ) * 2 ^ n * d = 2 ^ (n + 1) * d by ring] at h
          linarith
  have he_low : ∀ n, P.real {ω | S n ω ≠ s} ≤ ∫ ω, (S n ω - s) ^ 2 ∂P := fun n ↦ by
    have hpt : ∀ ω, {ω | S n ω ≠ s}.indicator (1 : Ω → ℝ) ω ≤ (S n ω - s) ^ 2 := fun ω ↦ by
      by_cases h : S n ω = s
      · rw [Set.indicator_of_notMem (by simp [h])]
        positivity
      · rw [Set.indicator_of_mem (show ω ∈ {ω | S n ω ≠ s} from h), Pi.one_apply]
        have hSv : S n ω = -1 ∨ S n ω = 0 ∨ S n ω = 1 := Real.sign_apply_eq _
        rcases hSv with h1 | h1 | h1 <;> rcases hs_cases with h2 | h2 <;>
          rw [h1, h2] at h ⊢ <;> first | exact absurd rfl h | norm_num
    rw [← integral_indicator_one (hmS n)]
    exact integral_mono (hind_err n) (hesq n) hpt
  -- the two series of the variance
  set u : ℕ → ℝ := fun n ↦ (∫ ω, (S n ω - s) ^ 2 ∂P) / r ^ (n + 1) with hu
  have hu0 : ∀ n, 0 ≤ u n := fun n ↦
    div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (hrpos (n + 1)).le
  have hexp1 : Summable fun n : ℕ ↦ Real.exp (-(2 ^ (n + 1) * d)) / r ^ (n + 1) := by
    simpa using summable_exp_div_pow hr0 hd0 1
  have hsumu : Summable u := by
    refine Summable.of_nonneg_of_le hu0 (fun n ↦ ?_) (hexp1.mul_left 4)
    simp only [hu]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (he_up n) (hrpos (n + 1)).le
  have hexp3 : Summable fun n : ℕ ↦ Real.exp (-(2 ^ (n + 1) * d)) / (r ^ 3) ^ (n + 1) :=
    summable_exp_div_pow hr0 hd0 3
  set K := ∑' n : ℕ, 4 * (Real.exp (-(2 ^ (n + 1) * d)) / (r ^ 3) ^ (n + 1)) with hK
  -- the energy identity, in expectation
  have hpartial : ∀ M, ∑ m ∈ range M, (1 - r) * r ^ m * ∫ ω, D m ω ^ 2 ∂P +
      r ^ M * ∫ ω, B M ω ^ 2 ∂P = (1 - r) * ∑ m ∈ range M, u m := fun M ↦ by
    have hpt : ∀ ω, ∑ m ∈ range M, (1 - r) * r ^ m * D m ω ^ 2 + r ^ M * B M ω ^ 2 =
        (1 - r) * ∑ m ∈ range M, (S m ω - s) ^ 2 / r ^ (m + 1) := fun ω ↦
      energy_eq hr0.ne' s (fun n ↦ S n ω) M
    have hI := integral_congr_ae (μ := P) (Eventually.of_forall hpt)
    rw [integral_add (integrable_finsetSum _ fun m _ ↦ (hDsq m).const_mul _)
        ((hBsq M).const_mul _), integral_finsetSum _ fun m _ ↦ (hDsq m).const_mul _,
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun m _ ↦ (hesq m).div_const _] at hI
    simp only [integral_const_mul, integral_div] at hI
    exact hI
  -- the remainder tends to `0`
  have hBup : ∀ M, ∫ ω, B M ω ^ 2 ∂P ≤ (1 - r) * K := fun M ↦ by
    have hpt : ∀ ω, B M ω ^ 2 ≤ (1 - r) * ∑ n ∈ range M, (S n ω - s) ^ 2 / (r ^ 3) ^ (n + 1) := by
      intro ω
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp [hB]
      have hg : ∀ n ∈ range M, 0 < r ^ (n + 1) := fun n _ ↦ hrpos (n + 1)
      have hcs := Finset.sq_sum_div_le_sum_sq_div (range M)
        (fun n ↦ (S n ω - s) / r ^ (n + 1)) hg
      have hgpos : 0 < ∑ n ∈ range M, r ^ (n + 1) :=
        Finset.sum_pos (fun n hn ↦ hg n hn) (Finset.nonempty_range_iff.2 hM.ne')
      rw [div_le_iff₀ hgpos] at hcs
      have hgeom : (1 - r) * ∑ n ∈ range M, r ^ (n + 1) ≤ 1 := by
        have h := geom_sum_mul r M
        have e : ∑ n ∈ range M, r ^ (n + 1) = r * ∑ n ∈ range M, r ^ n := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
        rw [e]
        have hrM : 0 ≤ r ^ M := (hrpos M).le
        nlinarith
      have hterm : ∀ n ∈ range M, ((S n ω - s) / r ^ (n + 1)) ^ 2 / r ^ (n + 1) =
          (S n ω - s) ^ 2 / (r ^ 3) ^ (n + 1) := fun n _ ↦ by
        have := hrpos (n + 1)
        rw [← pow_mul, show 3 * (n + 1) = (n + 1) + (n + 1) + (n + 1) by ring, pow_add, pow_add]
        field_simp
        ring
      rw [Finset.sum_congr rfl hterm] at hcs
      have hT0 : 0 ≤ ∑ n ∈ range M, (S n ω - s) ^ 2 / (r ^ 3) ^ (n + 1) :=
        Finset.sum_nonneg fun n _ ↦ div_nonneg (sq_nonneg _) (pow_pos (pow_pos hr0 3) _).le
      simp only [hB]
      rw [mul_pow]
      calc (1 - r) ^ 2 * (∑ n ∈ range M, (S n ω - s) / r ^ (n + 1)) ^ 2
          ≤ (1 - r) ^ 2 * ((∑ n ∈ range M, (S n ω - s) ^ 2 / (r ^ 3) ^ (n + 1)) *
              ∑ n ∈ range M, r ^ (n + 1)) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (1 - r) * ((1 - r) * ∑ n ∈ range M, r ^ (n + 1)) *
              ∑ n ∈ range M, (S n ω - s) ^ 2 / (r ^ 3) ^ (n + 1) := by ring
        _ ≤ (1 - r) * 1 * ∑ n ∈ range M, (S n ω - s) ^ 2 / (r ^ 3) ^ (n + 1) := by
            gcongr
        _ = _ := by ring
    have hint : Integrable (fun ω ↦ (1 - r) * ∑ n ∈ range M, (S n ω - s) ^ 2 / (r ^ 3) ^ (n + 1))
        P := (integrable_finsetSum _ fun n _ ↦ (hesq n).div_const _).const_mul _
    calc ∫ ω, B M ω ^ 2 ∂P
        ≤ ∫ ω, (1 - r) * ∑ n ∈ range M, (S n ω - s) ^ 2 / (r ^ 3) ^ (n + 1) ∂P :=
          integral_mono (hBsq M) hint hpt
      _ = (1 - r) * ∑ n ∈ range M, (∫ ω, (S n ω - s) ^ 2 ∂P) / (r ^ 3) ^ (n + 1) := by
          rw [integral_const_mul, integral_finsetSum _ fun n _ ↦ (hesq n).div_const _]
          simp only [integral_div]
      _ ≤ (1 - r) * ∑ n ∈ range M, 4 * (Real.exp (-(2 ^ (n + 1) * d)) / (r ^ 3) ^ (n + 1)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) hr1'
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (he_up n) (pow_pos (pow_pos hr0 3) _).le
      _ ≤ (1 - r) * K := by
          refine mul_le_mul_of_nonneg_left ?_ hr1'
          exact (hexp3.mul_left 4).sum_le_tsum _ (fun n _ ↦ by positivity)
  have hrem : Tendsto (fun M ↦ r ^ M * ∫ ω, B M ω ^ 2 ∂P) atTop (𝓝 0) := by
    have hK0 : 0 ≤ K := tsum_nonneg fun n ↦ by positivity
    have hlim : Tendsto (fun M : ℕ ↦ (1 - r) * r ^ M * K) atTop (𝓝 0) := by
      rcases hr1.lt_or_eq with hlt | heq
      · simpa using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hlt).const_mul (1 - r)).mul_const K
      · simp [heq]
    refine squeeze_zero (fun M ↦ mul_nonneg (hrpos M).le (integral_nonneg fun ω ↦ sq_nonneg _))
      (fun M ↦ ?_) hlim
    calc r ^ M * ∫ ω, B M ω ^ 2 ∂P ≤ r ^ M * ((1 - r) * K) :=
          mul_le_mul_of_nonneg_left (hBup M) (hrpos M).le
      _ = (1 - r) * r ^ M * K := by ring
  -- the series of the variances of the truncations
  set a : ℕ → ℝ := fun m ↦ (1 - r) * r ^ m * ∫ ω, D m ω ^ 2 ∂P with ha
  have ha0 : ∀ m, 0 ≤ a m := fun m ↦
    mul_nonneg (mul_nonneg hr1' (hrpos m).le) (integral_nonneg fun ω ↦ sq_nonneg _)
  have hsuma : Summable a := by
    refine summable_of_sum_range_le ha0 (c := (1 - r) * ∑' n, u n) fun M ↦ ?_
    have h := hpartial M
    have h1 : 0 ≤ r ^ M * ∫ ω, B M ω ^ 2 ∂P :=
      mul_nonneg (hrpos M).le (integral_nonneg fun ω ↦ sq_nonneg _)
    have h2 : ∑ m ∈ range M, u m ≤ ∑' n, u n := hsumu.sum_le_tsum _ (fun n _ ↦ hu0 n)
    have h3 : ∑ m ∈ range M, a m = ∑ m ∈ range M, (1 - r) * r ^ m * ∫ ω, D m ω ^ 2 ∂P := rfl
    nlinarith [mul_le_mul_of_nonneg_left h2 hr1']
  have hsum_eq : ∑' m, a m = (1 - r) * ∑' n, u n := by
    have h1 := hsuma.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun M ↦ ∑ m ∈ range M, a m) atTop (𝓝 ((1 - r) * ∑' n, u n)) := by
      have h := ((hsumu.hasSum.tendsto_sum_nat).const_mul (1 - r)).sub hrem
      rw [sub_zero] at h
      refine h.congr fun M ↦ ?_
      have := hpartial M
      simp only [ha]
      linarith
    exact tendsto_nhds_unique h1 h2
  -- the variance of the estimator
  set F : ℕ → Ω → ℝ := fun m ω ↦ (if N ω = m then 1 else 0) * D m ω ^ 2 with hF
  have hFint : ∀ m, Integrable (F m) P := fun m ↦
    (hDsq m).bdd_mul (c := 1) ((measurable_of_countable (fun k : ℕ ↦
      if k = m then (1 : ℝ) else 0)).comp hNm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        by_cases h : N ω = m <;> simp [h])
  have hFeq : ∀ m, ∫ ω, F m ω ∂P = a m := fun m ↦ by
    have h := integral_ite_mul hXm hNm hNX (fun k ↦ k = m)
      (ψ := fun x ↦ (Real.sign (θ - (∑ i ∈ range (2 ^ 0), x i) / 2 ^ 0) +
        ∑ n ∈ Icc 1 m, (Real.sign (θ - (∑ i ∈ range (2 ^ n), x i) / 2 ^ n) -
          Real.sign (θ - (∑ i ∈ range (2 ^ (n - 1)), x i) / 2 ^ (n - 1))) / r ^ n - s) ^ 2)
      ((((hsignm 0).add (Finset.measurable_sum _ fun n _ ↦
        ((hsignm n).sub (hsignm (n - 1))).div_const _)).sub measurable_const).pow_const 2)
    beta_reduce at h
    simp only [hF, ha]
    rw [h, hNeq]
    ring
  have hGF : ∀ ω, ENNReal.ofReal ((G ω - s) ^ 2) = ∑' m, ENNReal.ofReal (F m ω) := fun ω ↦ by
    rw [tsum_eq_single (N ω) fun m hm ↦ by simp [hF, Ne.symm hm]]
    simp only [hF, ↓reduceIte, one_mul, hD]
    rfl
  have hlint : ∫⁻ ω, ENNReal.ofReal ((G ω - s) ^ 2) ∂P = ENNReal.ofReal (∑' m, a m) := by
    rw [lintegral_congr hGF, lintegral_tsum fun m ↦ (hFint m).aemeasurable.ennreal_ofReal]
    rw [ENNReal.ofReal_tsum_of_nonneg ha0 hsuma]
    refine tsum_congr fun m ↦ ?_
    rw [← hFeq m, ofReal_integral_eq_lintegral_ofReal (hFint m)
      (Eventually.of_forall fun ω ↦ mul_nonneg (by by_cases h : N ω = m <;> simp [h])
        (sq_nonneg _))]
  have hGsm : AEStronglyMeasurable (fun ω ↦ (G ω - s) ^ 2) P :=
    ((hGm.sub measurable_const).pow_const 2).aestronglyMeasurable
  have hGsq : Integrable (fun ω ↦ (G ω - s) ^ 2) P :=
    ⟨hGsm, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ sq_nonneg _)).2
      (by rw [hlint]; exact ENNReal.ofReal_lt_top)⟩
  have hvar : ∫ ω, (G ω - s) ^ 2 ∂P = (1 - r) * ∑' n, u n := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg _) hGsm,
      hlint, ENNReal.toReal_ofReal (tsum_nonneg ha0), hsum_eq]
  have hmem : MemLp G 2 P := by
    have h := (memLp_two_iff_integrable_sq (hGm.sub measurable_const).aestronglyMeasurable).2 hGsq
    have e : G = (fun ω ↦ G ω - s) + fun _ ↦ s := by
      funext ω
      simp
    rw [e]
    exact h.add (memLp_const s)
  have hGint : Integrable G P := hmem.integrable one_le_two
  have hTsum_int : Integrable (fun ω ↦ ∑' n, T n ω) P :=
    (hGint.sub (hSint 0)).congr (Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply]
      rw [hGtsum]
      ring)
  refine ⟨hGint, ?_, hmem, hsumu, hvar, hexp1, ?_, fun n ↦ ?_⟩
  · calc ∫ ω, G ω ∂P = ∫ ω, (S 0 ω + ∑' n, T n ω) ∂P := integral_congr_ae
          (Eventually.of_forall hGtsum)
      _ = s := by rw [integral_add (hSint 0) hTsum_int, hsumint]; ring
  · calc ∫ ω, (G ω - s) ^ 2 ∂P = (1 - r) * ∑' n, u n := hvar
      _ ≤ (1 - r) * ∑' n : ℕ, 4 * (Real.exp (-(2 ^ (n + 1) * d)) / r ^ (n + 1)) := by
          refine mul_le_mul_of_nonneg_left (hsumu.tsum_le_tsum (fun n ↦ ?_)
            (hexp1.mul_left 4)) hr1'
          simp only [hu]
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (he_up n) (hrpos (n + 1)).le
      _ = 4 * (1 - r) * ∑' n : ℕ, Real.exp (-(2 ^ (n + 1) * d)) / r ^ (n + 1) := by
          rw [tsum_mul_left]
          ring
  · rw [hvar, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (he_low n)
      (hrpos (n + 1)).le).trans (hsumu.le_tsum n fun j _ ↦ hu0 j)) hr1'

end MathlibExt.Probability.BernoulliWassersteinGradient
