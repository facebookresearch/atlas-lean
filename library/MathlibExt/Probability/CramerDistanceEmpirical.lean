/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CramerDistance
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.Probability.Independence.Basic

/-!
# The Cramér distance to an empirical law

Let `X₁, …, Xₘ` be pairwise independent real random variables with law `P`, and `P̂` their
empirical law. The expected squared Cramér distance from `P̂` to a law `Q` is the squared Cramér
distance from `P` to `Q` plus `(1/m) ∫ F_P (1 - F_P)`, a term that does not depend on `Q` and is
finite when `P` has a finite first moment. So, for `P` with a finite first moment and `m ≥ 1`, the
expected sample loss and the true loss have the same minimizers over any family of laws.

The 1-Wasserstein distance has no such property: for Bernoulli laws `P` with parameter `p` and
`Q_q` with parameter `q`, `W₁(P, Q_q) = |p - q|`, while the expected distance `E W₁(δ_X, Q_q)`
from one sample `X` of `P` is `p (1 - q) + (1 - p) q`, minimized at `q = 0` when `p < 1/2` and
at `q = 1` when `p > 1/2`.

## Main statements

* `lintegral_cramerDistance_empirical_sq`: the expected squared Cramér distance to the empirical
  law, and, for `P` with a finite first moment, the equality of the minimizers.
* `wasserstein_one_bernoulli_sample`: the Bernoulli counterexample for the 1-Wasserstein
  distance (`wasserstein 1` of `MathlibExt.MeasureTheory.OptimalTransport.Wasserstein`, the
  coupling definition on the real line with its usual distance).
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open scoped ENNReal NNReal

namespace MathlibExt.Probability.CramerDistance

/-! ### The Cramér distance -/

-- The squared Cramér distance as the integral of the squared difference of the distribution
-- functions.
private theorem cramerDistance_sq (ν₁ ν₂ : ProbabilityMeasure ℝ) :
    cramerDistance ν₁ ν₂ ^ 2 =
      ∫⁻ t, ENNReal.ofReal ((cdf (ν₁ : Measure ℝ) t - cdf (ν₂ : Measure ℝ) t) ^ 2) := by
  rw [cramerDistance_eq_lintegral, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

-- The distribution function of an empirical law.
private theorem cdf_empirical {m : ℕ} (x : Fin m → ℝ) {ν : ProbabilityMeasure ℝ}
    (hν : (ν : Measure ℝ) = (m : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)) (t : ℝ) :
    cdf (ν : Measure ℝ) t = (m : ℝ)⁻¹ * ∑ i, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i) := by
  rw [cdf_eq_real, measureReal_def, hν, smul_apply, sum_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : x i ∈ Iic t <;> simp [h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- At a fixed `t`, the expected squared deviation of the empirical distribution function from a
-- constant `c`, with its integrability.
private theorem integral_empirical_sub_sq [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {X : Fin m → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) {P : ProbabilityMeasure ℝ}
    (hlaw : ∀ i, μ.map (X i) = P) (t c : ℝ) :
    Integrable (fun ω ↦ ((m : ℝ)⁻¹ * ∑ i, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω) - c) ^ 2)
      μ ∧
    ∫ ω, ((m : ℝ)⁻¹ * ∑ i, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω) - c) ^ 2 ∂μ =
      (cdf (P : Measure ℝ) t - c) ^ 2 +
        cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t) / m := by
  set A : Fin m → Set Ω := fun i ↦ X i ⁻¹' Iic t
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ hX i measurableSet_Iic
  have hint : ∀ s, MeasurableSet s → Integrable (s.indicator (1 : Ω → ℝ)) μ :=
    fun s hs ↦ (integrable_const 1).indicator hs
  have hPA : ∀ i, μ.real (A i) = cdf (P : Measure ℝ) t := fun i ↦ by
    rw [measureReal_def, ← Measure.map_apply (hX i) measurableSet_Iic, hlaw i, cdf_eq_real,
      measureReal_def]
  have hinter : ∀ i j, μ.real (A i ∩ A j) = cdf (P : Measure ℝ) t ^ 2 +
      if i = j then cdf (P : Measure ℝ) t - cdf (P : Measure ℝ) t ^ 2 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [inter_self, hPA]
      simp only [↓reduceIte]
      ring
    · simp only [hij, ↓reduceIte, add_zero]
      rw [measureReal_def,
        (hind hij).measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      change μ.real (A i) * μ.real (A j) = _
      rw [hPA, hPA, sq]
  have hpt : (fun ω ↦ ((m : ℝ)⁻¹ * ∑ i, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω) - c) ^ 2) =
      fun ω ↦ (m : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (A i ∩ A j).indicator 1 ω -
        2 * c * (m : ℝ)⁻¹ * ∑ i, (A i).indicator 1 ω + c ^ 2 := by
    funext ω
    have h1 : ∀ i, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω) = (A i).indicator 1 ω :=
      fun i ↦ rfl
    simp only [h1, inter_indicator_one, Pi.mul_apply]
    rw [← Finset.sum_mul_sum]
    ring
  have hI1 : Integrable (fun ω ↦ (m : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (A i ∩ A j).indicator 1 ω) μ :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      hint _ ((hA i).inter (hA j))).const_mul _
  have hI2 : Integrable (fun ω ↦ 2 * c * (m : ℝ)⁻¹ * ∑ i, (A i).indicator 1 ω) μ :=
    (integrable_finsetSum _ fun i _ ↦ hint _ (hA i)).const_mul _
  have hI12 : Integrable (fun ω ↦ (m : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (A i ∩ A j).indicator 1 ω -
      2 * c * (m : ℝ)⁻¹ * ∑ i, (A i).indicator 1 ω) μ := hI1.sub hI2
  refine ⟨hpt ▸ hI12.add (integrable_const _), ?_⟩
  rw [hpt, integral_add hI12 (integrable_const _), integral_sub hI1 hI2,
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint _ ((hA i).inter (hA j)),
    integral_finsetSum _ fun i _ ↦ hint _ (hA i), integral_const]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ ((hA _).inter (hA j)),
    integral_indicator_one ((hA _).inter (hA _)), integral_indicator_one (hA _), hinter, hPA]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, probReal_univ, smul_eq_mul,
    one_mul]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  field_simp
  ring

/-- **The expected squared Cramér distance to an empirical law.** Let $X_1, \dots, X_m$, with
$m \ge 1$, be pairwise independent real random variables on a probability space, each with law
$P$, a Borel probability measure on $\mathbb{R}$ with distribution function $F_P$, and let
$\hat P = \frac{1}{m} \sum_{i=1}^{m} \delta_{X_i}$ be their empirical law. For Borel probability
measures $\nu_1, \nu_2$ on $\mathbb{R}$ let
$\ell_2^2(\nu_1, \nu_2) = \int_{\mathbb{R}} (F_{\nu_1}(t) - F_{\nu_2}(t))^2 \, dt$ be the squared
Cramér distance, in $[0, \infty]$. Then, for every Borel probability measure $Q$ on
$\mathbb{R}$,

$$\mathbb{E}\bigl[\ell_2^2(\hat P, Q)\bigr] = \ell_2^2(P, Q) +
  \frac{1}{m} \int_{\mathbb{R}} F_P(t)\,(1 - F_P(t)) \, dt$$

in $[0, \infty]$. If moreover $P$ has a finite first moment, the last integral is finite, and
for all Borel probability measures $Q$ and $Q'$ on $\mathbb{R}$,
$\mathbb{E}[\ell_2^2(\hat P, Q)] \le \mathbb{E}[\ell_2^2(\hat P, Q')]$ if and only if
$\ell_2^2(P, Q) \le \ell_2^2(P, Q')$.

So, when $P$ has a finite first moment, the expected squared Cramér distance to the empirical law
and the squared Cramér distance to $P$ have the same minimizers over any family of laws, for every
sample size $m$.

Source: derived here. Background: M. G. Bellemare, I. Danihelka, W. Dabney, S. Mohamed,
B. Lakshminarayanan, S. Hoyer and R. Munos, *The Cramer Distance as a Solution to Biased
Wasserstein Gradients*, arXiv:1705.10743, 2017 (not read; unverified). -/
theorem lintegral_cramerDistance_empirical_sq [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {X : Fin m → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) {P : ProbabilityMeasure ℝ}
    (hlaw : ∀ i, μ.map (X i) = P) {Phat : Ω → ProbabilityMeasure ℝ}
    (hPhat : ∀ ω, (Phat ω : Measure ℝ) = (m : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (X i ω)) :
    (∀ Q : ProbabilityMeasure ℝ, ∫⁻ ω, cramerDistance (Phat ω) Q ^ 2 ∂μ =
      cramerDistance P Q ^ 2 + (m : ℝ≥0∞)⁻¹ *
        ∫⁻ t, ENNReal.ofReal (cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t))) ∧
    (Integrable (fun x : ℝ ↦ x) (P : Measure ℝ) →
      ∫⁻ t, ENNReal.ofReal (cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t)) < ∞ ∧
      ∀ Q Q' : ProbabilityMeasure ℝ,
        (∫⁻ ω, cramerDistance (Phat ω) Q ^ 2 ∂μ ≤ ∫⁻ ω, cramerDistance (Phat ω) Q' ^ 2 ∂μ ↔
          cramerDistance P Q ^ 2 ≤ cramerDistance P Q' ^ 2)) := by
  have hF0 : ∀ t, 0 ≤ cdf (P : Measure ℝ) t := cdf_nonneg _
  have hF1 : ∀ t, cdf (P : Measure ℝ) t ≤ 1 := cdf_le_one _
  have hFm : Measurable (cdf (P : Measure ℝ)) := (cdf (P : Measure ℝ)).mono.measurable
  have hA1 : ∀ Q : ProbabilityMeasure ℝ, ∫⁻ ω, cramerDistance (Phat ω) Q ^ 2 ∂μ =
      cramerDistance P Q ^ 2 + (m : ℝ≥0∞)⁻¹ *
        ∫⁻ t, ENNReal.ofReal (cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t)) := by
    intro Q
    have hGm : Measurable (cdf (Q : Measure ℝ)) := (cdf (Q : Measure ℝ)).mono.measurable
    simp_rw [cramerDistance_sq, cdf_empirical _ (hPhat _)]
    have hmeas : Measurable fun p : Ω × ℝ ↦ ENNReal.ofReal (((m : ℝ)⁻¹ *
        ∑ i, (Iic p.2).indicator (fun _ ↦ (1 : ℝ)) (X i p.1) - cdf (Q : Measure ℝ) p.2) ^ 2) := by
      refine ENNReal.measurable_ofReal.comp (((measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ ?_)).sub (hGm.comp measurable_snd)).pow_const 2)
      simp only [Set.indicator_apply, mem_Iic]
      exact Measurable.ite (measurableSet_le ((hX i).comp measurable_fst) measurable_snd)
        measurable_const measurable_const
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    have key : ∀ t, ∫⁻ ω, ENNReal.ofReal (((m : ℝ)⁻¹ *
        ∑ i, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω) - cdf (Q : Measure ℝ) t) ^ 2) ∂μ =
        ENNReal.ofReal ((cdf (P : Measure ℝ) t - cdf (Q : Measure ℝ) t) ^ 2) +
          (m : ℝ≥0∞)⁻¹ *
            ENNReal.ofReal (cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t)) := by
      intro t
      obtain ⟨hi, he⟩ := integral_empirical_sub_sq hm hX hind hlaw t (cdf (Q : Measure ℝ) t)
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ ↦
        sq_nonneg _), he, ENNReal.ofReal_add (sq_nonneg _)
        (div_nonneg (mul_nonneg (hF0 t) (by linarith [hF1 t])) (Nat.cast_nonneg m)),
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hm), ENNReal.ofReal_natCast, div_eq_mul_inv,
        mul_comm]
    have hm1 : Measurable fun t ↦
        ENNReal.ofReal ((cdf (P : Measure ℝ) t - cdf (Q : Measure ℝ) t) ^ 2) :=
      ENNReal.measurable_ofReal.comp ((hFm.sub hGm).pow_const 2)
    have hm2 : Measurable fun t ↦
        ENNReal.ofReal (cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t)) :=
      ENNReal.measurable_ofReal.comp (hFm.mul (measurable_const.sub hFm))
    simp_rw [key]
    rw [lintegral_add_left hm1, lintegral_const_mul _ hm2]
  refine ⟨hA1, fun hP ↦ ?_⟩
  -- The extra term is at most twice the first absolute moment.
  set S : Set (ℝ × ℝ) := {z | |z.1| ≤ |z.2|}
  have hS : MeasurableSet S := measurableSet_le (continuous_abs.measurable.comp measurable_fst)
    (continuous_abs.measurable.comp measurable_snd)
  have hpt : ∀ t, ENNReal.ofReal (cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t)) ≤
      (P : Measure ℝ) (Prod.mk t ⁻¹' S) := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · calc ENNReal.ofReal (cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t))
          ≤ ENNReal.ofReal (1 - cdf (P : Measure ℝ) t) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [hF0 t, hF1 t])
        _ = (P : Measure ℝ) (Ioi t) := by
          rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, cdf_eq_real, measureReal_def,
            ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ _ := measure_mono fun x (hx : t < x) ↦ by
          change |t| ≤ |x|
          rw [abs_of_nonneg ht, abs_of_pos (ht.trans_lt hx)]
          exact hx.le
    · calc ENNReal.ofReal (cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t))
          ≤ ENNReal.ofReal (cdf (P : Measure ℝ) t) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [hF0 t, hF1 t])
        _ = (P : Measure ℝ) (Iic t) := by
          rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ _ := measure_mono fun x (hx : x ≤ t) ↦ by
          change |t| ≤ |x|
          rw [abs_of_neg ht, abs_of_neg (hx.trans_lt ht)]
          linarith
  have hbound : ∫⁻ t, ENNReal.ofReal (cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t)) ≤
      2 * ∫⁻ x, ENNReal.ofReal |x| ∂(P : Measure ℝ) := by
    calc ∫⁻ t, ENNReal.ofReal (cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t))
        ≤ ∫⁻ t, (P : Measure ℝ) (Prod.mk t ⁻¹' S) :=
          lintegral_mono hpt
      _ = (volume.prod (P : Measure ℝ)) S := (Measure.prod_apply hS).symm
      _ = ∫⁻ x, volume ((fun t ↦ (t, x)) ⁻¹' S) ∂(P : Measure ℝ) := Measure.prod_apply_symm hS
      _ = ∫⁻ x, 2 * ENNReal.ofReal |x| ∂(P : Measure ℝ) := by
          refine lintegral_congr fun x ↦ ?_
          have : (fun t ↦ (t, x)) ⁻¹' S = Icc (-|x|) |x| := by
            ext t
            simp [S, abs_le]
          rw [this, Real.volume_Icc, show |x| - -|x| = 2 * |x| by ring,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      _ = 2 * ∫⁻ x, ENNReal.ofReal |x| ∂(P : Measure ℝ) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp continuous_abs.measurable)
  have hmom : ∫⁻ x, ENNReal.ofReal |x| ∂(P : Measure ℝ) < ∞ := by
    have h := (hasFiniteIntegral_iff_norm fun x : ℝ ↦ x).1 hP.2
    simpa [Real.norm_eq_abs] using h
  have hfin : ∫⁻ t, ENNReal.ofReal (cdf (P : Measure ℝ) t * (1 - cdf (P : Measure ℝ) t)) < ∞ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hmom)
  refine ⟨hfin, fun Q Q' ↦ ?_⟩
  rw [hA1 Q, hA1 Q', ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hm.ne')) hfin.ne)]

/-! ### The 1-Wasserstein distance between Bernoulli laws -/

-- The 1-Wasserstein distance between Bernoulli laws on the real line is at least `|p - q|`,
-- by the 1-Lipschitz function that clips to `[0, 1]`.
private theorem ofReal_abs_sub_le_wasserstein {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) {μ ν : ProbabilityMeasure ℝ}
    (hμ : (μ : Measure ℝ) = ENNReal.ofReal (1 - p) • Measure.dirac 0 +
      ENNReal.ofReal p • Measure.dirac 1)
    (hν : (ν : Measure ℝ) = ENNReal.ofReal (1 - q) • Measure.dirac 0 +
      ENNReal.ofReal q • Measure.dirac 1) :
    ENNReal.ofReal |p - q| ≤ wasserstein 1 μ ν := by
  set g : ℝ → ℝ≥0 := fun x ↦ (min x 1).toNNReal
  have hg : LipschitzWith 1 g := by
    have h := Real.lipschitzWith_toNNReal.comp (LipschitzWith.id.min_const 1)
    rw [one_mul] at h
    exact h
  have hint : ∀ (r : ℝ) (κ : ProbabilityMeasure ℝ), r ∈ Icc (0 : ℝ) 1 →
      (κ : Measure ℝ) = ENNReal.ofReal (1 - r) • Measure.dirac 0 +
        ENNReal.ofReal r • Measure.dirac 1 → ∫⁻ x, (g x : ℝ≥0∞) ∂(κ : Measure ℝ) =
          ENNReal.ofReal r := by
    intro r κ _ hκ
    rw [hκ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    simp [g]
  have h1 := lintegral_le_add_mul_wasserstein_one hg μ ν
  have h2 := lintegral_le_add_mul_wasserstein_one hg ν μ
  rw [hint p μ hp hμ, hint q ν hq hν, ENNReal.coe_one, one_mul] at h1
  rw [hint p μ hp hμ, hint q ν hq hν, ENNReal.coe_one, one_mul, wasserstein_comm] at h2
  rcases le_total q p with hqp | hpq
  · rw [abs_of_nonneg (sub_nonneg.2 hqp), ENNReal.ofReal_sub _ hq.1]
    exact tsub_le_iff_left.2 h1
  · rw [abs_of_nonpos (sub_nonpos.2 hpq), neg_sub, ENNReal.ofReal_sub _ hp.1]
    exact tsub_le_iff_left.2 h2

-- For `p ≤ q`, the coupling that moves mass `q - p` from `0` to `1` costs `q - p`.
private theorem wasserstein_le_of_le {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    {μ ν : ProbabilityMeasure ℝ}
    (hμ : (μ : Measure ℝ) = ENNReal.ofReal (1 - p) • Measure.dirac 0 +
      ENNReal.ofReal p • Measure.dirac 1)
    (hν : (ν : Measure ℝ) = ENNReal.ofReal (1 - q) • Measure.dirac 0 +
      ENNReal.ofReal q • Measure.dirac 1) :
    wasserstein 1 μ ν ≤ ENNReal.ofReal (q - p) := by
  set π : Measure (ℝ × ℝ) := ENNReal.ofReal (1 - q) • Measure.dirac (0, 0) +
    ENNReal.ofReal (q - p) • Measure.dirac (0, 1) + ENNReal.ofReal p • Measure.dirac (1, 1)
  have hπ : IsProbabilityMeasure π := by
    constructor
    simp only [π, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) hp]
    norm_num
  have hc : IsCoupling μ ν ⟨π, hπ⟩ := by
    refine ⟨?_, ?_⟩
    · change (μ : Measure ℝ) = π.map Prod.fst
      simp only [π, Measure.map_add _ _ measurable_fst, Measure.map_smul _
        measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
      rw [hμ, ← add_smul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 3
      ring
    · change (ν : Measure ℝ) = π.map Prod.snd
      simp only [π, Measure.map_add _ _ measurable_snd, Measure.map_smul _
        measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd]
      rw [hν, add_assoc, ← add_smul, ← ENNReal.ofReal_add (by linarith) hp]
      congr 3
      ring
  calc wasserstein 1 μ ν ≤ (∫⁻ z, edist z.1 z.2 ^ (1 : ℝ) ∂π) ^ (1 / (1 : ℝ)) :=
        wasserstein_le_of_isCoupling zero_le_one hc
    _ = ENNReal.ofReal (q - p) := by
        simp [π, lintegral_add_measure, lintegral_smul_measure, edist_dist, Real.dist_eq]

-- The 1-Wasserstein distance between Bernoulli laws on the real line.
private theorem wasserstein_bernoulli {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) {μ ν : ProbabilityMeasure ℝ}
    (hμ : (μ : Measure ℝ) = ENNReal.ofReal (1 - p) • Measure.dirac 0 +
      ENNReal.ofReal p • Measure.dirac 1)
    (hν : (ν : Measure ℝ) = ENNReal.ofReal (1 - q) • Measure.dirac 0 +
      ENNReal.ofReal q • Measure.dirac 1) :
    wasserstein 1 μ ν = ENNReal.ofReal |p - q| := by
  refine le_antisymm ?_ (ofReal_abs_sub_le_wasserstein hp hq hμ hν)
  rcases le_total p q with hpq | hqp
  · rw [abs_of_nonpos (sub_nonpos.2 hpq), neg_sub]
    exact wasserstein_le_of_le hp.1 hpq hq.2 hμ hν
  · rw [abs_of_nonneg (sub_nonneg.2 hqp), wasserstein_comm]
    exact wasserstein_le_of_le hq.1 hqp hp.2 hν hμ

/-- **The 1-Wasserstein distance to one sample of a Bernoulli law.** For $q \in [0, 1]$ let
$Q_q = (1 - q)\,\delta_0 + q\,\delta_1$ be the Bernoulli law with parameter $q$, a Borel
probability measure on $\mathbb{R}$, let $p \in [0, 1]$ and $P = Q_p$, and let $W_1$ be the
1-Wasserstein distance on Borel probability measures on $\mathbb{R}$ for the distance
$|x - y|$: the infimum, over all couplings $\pi$ of the two laws, of
$\int |x - y| \, d\pi(x, y)$. For a random variable $X$ with law $P$, write
$\mathbb{E}[W_1(\delta_X, Q_q)] = \int W_1(\delta_x, Q_q) \, dP(x)$. Then:

1. for every $q \in [0, 1]$, $W_1(P, Q_q) = |p - q|$, which vanishes only at $q = p$;
2. for every $q \in [0, 1]$, $\mathbb{E}[W_1(\delta_X, Q_q)] = p(1 - q) + (1 - p)q$;
3. if $p < 1/2$, then $\mathbb{E}[W_1(\delta_X, Q_0)] < \mathbb{E}[W_1(\delta_X, Q_q)]$ for
   every $q \in (0, 1]$, so $q = 0$ is the only minimizer over $[0, 1]$ of the expected
   distance to one sample;
4. if $p > 1/2$, then $\mathbb{E}[W_1(\delta_X, Q_1)] < \mathbb{E}[W_1(\delta_X, Q_q)]$ for
   every $q \in [0, 1)$, so $q = 1$ is the only minimizer.

So, when $0 < p < 1$ and $p \ne 1/2$, minimizing the expected 1-Wasserstein distance to one sample
selects a law other than $P$, the only minimizer of the 1-Wasserstein distance to $P$.

Source: derived here. Background: M. G. Bellemare, I. Danihelka, W. Dabney, S. Mohamed,
B. Lakshminarayanan, S. Hoyer and R. Munos, *The Cramer Distance as a Solution to Biased
Wasserstein Gradients*, arXiv:1705.10743, 2017 (not read; unverified). -/
theorem wasserstein_one_bernoulli_sample {Q : ℝ → ProbabilityMeasure ℝ}
    (hQ : ∀ q ∈ Icc (0 : ℝ) 1, (Q q : Measure ℝ) =
      ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (∀ q ∈ Icc (0 : ℝ) 1, wasserstein 1 (Q p) (Q q) = ENNReal.ofReal |p - q| ∧
      (wasserstein 1 (Q p) (Q q) = 0 ↔ q = p)) ∧
    (∀ q ∈ Icc (0 : ℝ) 1, ∫⁻ x, wasserstein 1 ⟨Measure.dirac x, inferInstance⟩ (Q q)
      ∂(Q p : Measure ℝ) = ENNReal.ofReal (p * (1 - q) + (1 - p) * q)) ∧
    (p < 1 / 2 → ∀ q ∈ Icc (0 : ℝ) 1, q ≠ 0 →
      ∫⁻ x, wasserstein 1 ⟨Measure.dirac x, inferInstance⟩ (Q 0) ∂(Q p : Measure ℝ) <
        ∫⁻ x, wasserstein 1 ⟨Measure.dirac x, inferInstance⟩ (Q q) ∂(Q p : Measure ℝ)) ∧
    (1 / 2 < p → ∀ q ∈ Icc (0 : ℝ) 1, q ≠ 1 →
      ∫⁻ x, wasserstein 1 ⟨Measure.dirac x, inferInstance⟩ (Q 1) ∂(Q p : Measure ℝ) <
        ∫⁻ x, wasserstein 1 ⟨Measure.dirac x, inferInstance⟩ (Q q) ∂(Q p : Measure ℝ)) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hδ0 : ((⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) =
      ENNReal.ofReal (1 - 0) • Measure.dirac 0 + ENNReal.ofReal 0 • Measure.dirac 1 := by simp
  have hδ1 : ((⟨Measure.dirac 1, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) =
      ENNReal.ofReal (1 - 1) • Measure.dirac 0 + ENNReal.ofReal 1 • Measure.dirac 1 := by simp
  have hE : ∀ q ∈ Icc (0 : ℝ) 1, ∫⁻ x, wasserstein 1 ⟨Measure.dirac x, inferInstance⟩ (Q q)
      ∂(Q p : Measure ℝ) = ENNReal.ofReal (p * (1 - q) + (1 - p) * q) := by
    intro q hq
    rw [hQ p hp, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, wasserstein_bernoulli h01 hq hδ0 (hQ q hq),
      wasserstein_bernoulli h11 hq hδ1 (hQ q hq), zero_sub, abs_neg, abs_of_nonneg hq.1,
      abs_of_nonneg (sub_nonneg.2 hq.2), smul_eq_mul, smul_eq_mul,
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 - p by linarith [hp.2]),
      ← ENNReal.ofReal_mul hp.1, ← ENNReal.ofReal_add (by nlinarith [hp.2, hq.1])
      (by nlinarith [hp.1, hq.2])]
    congr 1
    ring
  have hlt : ∀ a b : ℝ, 0 ≤ a → a < b → ENNReal.ofReal a < ENNReal.ofReal b :=
    fun a b ha hab ↦ (ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hab)).2 hab
  refine ⟨fun q hq ↦ ⟨wasserstein_bernoulli hp hq (hQ p hp) (hQ q hq), ?_⟩, hE,
    fun hp2 q hq hq0 ↦ ?_, fun hp2 q hq hq1 ↦ ?_⟩
  · rw [wasserstein_bernoulli hp hq (hQ p hp) (hQ q hq), ENNReal.ofReal_eq_zero,
      abs_nonpos_iff, sub_eq_zero, eq_comm]
  · rw [hE 0 h01, hE q hq]
    have hq0' : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hq0)
    exact hlt _ _ (by nlinarith [hp.1]) (by nlinarith)
  · rw [hE 1 h11, hE q hq]
    have hq1' : q < 1 := lt_of_le_of_ne hq.2 hq1
    exact hlt _ _ (by nlinarith [hp.2]) (by nlinarith)

end MathlibExt.Probability.CramerDistance
