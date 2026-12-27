/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.Distributions.GaussianErf
import MathlibExt.Probability.Distributions.GaussianSignalInNoise

/-!
# Many short tests or a few long ones

A team has many ideas and a fixed number $N$ of users for its tests. Is it better to test many
ideas on few users each, or a few ideas on many users?

Each idea has an unknown effect $\Delta$, normal with mean $0$ and variance $\sigma^2$. A test of
the idea on $n$ users measures $\Delta + Z$, with a noise $Z$ independent of $\Delta$, normal with
mean $0$ and variance $s^2/n$, and the idea is adopted when the measured effect is positive. With
$m$ ideas and $N/m$ users for each, the mean total gain is
$$G(m) = \frac{m\,\sigma^2}{\sqrt{2\pi(\sigma^2 + s^2 m/N)}} = \frac{c\,m}{\sqrt{1 + rm/N}},
\qquad c = \frac{\sigma}{\sqrt{2\pi}},\quad r = \frac{s^2}{\sigma^2} \quad (\sigma > 0).$$

* `integral_gain_of_tests`: with noises of variance $w$, the mean total gain of $m$ tests is
  $m\,\sigma^2/\sqrt{2\pi(\sigma^2 + w)}$; $w = s^2 m/N$ gives $G(m)$.
* `totalGain_spec`: for $\sigma > 0$, $G$ is strictly increasing on $[0, \infty)$ and
  $G(2m) \ge \sqrt2\,G(m)$; if moreover $s \ne 0$, then $G(m) \le c\sqrt{mN/r}$ and
  $G(m)/\sqrt m \to c\sqrt{N/r}$ as $m \to \infty$.
* `netGain_max_iff`: if every tested idea costs $k > 0$, the net gain $G(m) - km$ is largest at
  exactly one $m \ge 0$: $m = 0$ when $k \ge c$, and $m = tN/r$ when $k < c$, where $t > 0$ solves
  $c(2 + t) = 2k(1 + t)^{3/2}$ and depends only on $c$ and $k$.

**Reading.** When ideas are free and $\sigma \ne 0$, more ideas always give a larger mean total
gain, however few users each test has. With a price $k < c$ per idea, the best number of ideas is
proportional to the number of users, and the best number of users per idea, $N/m = r/t$, depends on
the price, on the noise and on the spread of the effects, not on $N$; with a price $k \ge c$ it is
best to test nothing. Nothing is claimed on several versions of one idea, on effects that interact,
or on ideas whose effects are negative on average.

## References

* J. J. Heckman, Sample Selection Bias as a Specification Error, Econometrica 47(1) (1979), 153-161
  (not read; unverified)
* E. M. Azevedo, A. Deng, J. L. Montiel Olea, J. Rao and E. G. Weyl, *A/B Testing with Fat
  Tails*, Journal of Political Economy 128, 2020 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace Cslib.MachineLearning.Bandit.ManyShortTests

-- The mean total gain of `m` ideas with effects of variance `σ²`, each tested on `N / m` users
-- with a noise of variance `s²` per user.
@[nolint docBlame]
noncomputable def totalGain (σ s N m : ℝ) : ℝ :=
  m * (σ ^ 2 / √(2 * Real.pi * (σ ^ 2 + s ^ 2 * m / N)))

-- The mean total gain `c m / √(1 + r m / N)` of `m` ideas minus a price `k` per idea.
@[nolint docBlame]
noncomputable def netGain (c k r N m : ℝ) : ℝ := c * m / √(1 + r * m / N) - k * m

-- For `W` normal with mean `0` and variance `v`, the mean of `max(W, 0)` is `√v / √(2π)`.
private theorem integral_ite_pos_gaussianReal (v : ℝ≥0) :
    ∫ x, (if 0 < x then x else 0) ∂gaussianReal 0 v = √v / √(2 * Real.pi) := by
  have h : (fun x : ℝ ↦ if 0 < x then x else 0) = fun x ↦ max (x - 0) 0 := by
    funext x
    split_ifs with hx
    · rw [sub_zero, max_eq_left hx.le]
    · rw [sub_zero, max_eq_right (not_lt.mp hx)]
  rw [h]
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var]
  · rw [integral_max_sub_gaussianReal 0 0 hv, ← Real.sqrt_div' _ (by positivity)]
    simp

-- A law `N(0, v)` makes the measure a probability measure.
private theorem isProbabilityMeasure_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → ℝ} (hD : Measurable D) {v : ℝ≥0} (hDl : P.map D = gaussianReal 0 v) :
    IsProbabilityMeasure P := by
  constructor
  have h := congrArg (fun μ : Measure ℝ ↦ μ univ) hDl
  simp only [Measure.map_apply hD MeasurableSet.univ, preimage_univ, measure_univ] at h
  exact h

-- A random variable with law `N(0, v)` is integrable.
private theorem integrable_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → ℝ} (hD : Measurable D) {v : ℝ≥0} (hDl : P.map D = gaussianReal 0 v) :
    Integrable D P := by
  have h : Integrable (fun x : ℝ ↦ x) (P.map D) := by
    rw [hDl]
    exact (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
  exact (integrable_map_measure aestronglyMeasurable_id hD.aemeasurable).mp h

-- A random variable with law `N(0, 0)` is almost surely `0`.
private theorem ae_eq_zero_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → ℝ} (hD : Measurable D) (hDl : P.map D = gaussianReal 0 0) : D =ᵐ[P] 0 := by
  have h : ∀ᵐ x ∂(P.map D), x = 0 := by
    rw [hDl, gaussianReal_zero_var, ae_dirac_iff (measurableSet_singleton 0)]
  exact (ae_map_iff hD.aemeasurable (measurableSet_singleton 0)).mp h

-- The mean gain of one test.
private theorem integral_gain_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {v w : ℝ≥0}
    {D Z : Ω → ℝ} (hD : Measurable D) (hZ : Measurable Z) (hind : IndepFun D Z P)
    (hDl : P.map D = gaussianReal 0 v) (hZl : P.map Z = gaussianReal 0 w) :
    ∫ ω, (if 0 < D ω + Z ω then D ω else 0) ∂P = v / √(2 * Real.pi * (v + w)) := by
  have := isProbabilityMeasure_of_map hD hDl
  set W : Ω → ℝ := fun ω ↦ D ω + Z ω with hWdef
  have hWm : Measurable W := hD.add hZ
  have hWl : P.map W = gaussianReal 0 (v + w) := by
    have h := gaussianReal_add_gaussianReal_of_indepFun hind ⟨hD.aemeasurable, hDl⟩
      ⟨hZ.aemeasurable, hZl⟩
    rw [zero_add] at h
    exact h
  have hDi := integrable_of_map hD hDl
  have hWi := integrable_of_map hWm hWl
  set S : Set Ω := {ω | 0 < W ω} with hSdef
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hWm
  have hif : ∀ f : Ω → ℝ, (fun ω ↦ if 0 < W ω then f ω else 0) = S.indicator f := by
    intro f
    funext ω
    simp [hSdef, Set.indicator_apply]
  -- The gain is a multiple of the mean of `max(W, 0)`.
  have hA : ∫ ω, (if 0 < W ω then D ω else 0) ∂P =
      v / (v + w) * ∫ ω, (if 0 < W ω then W ω else 0) ∂P := by
    rw [hif D, hif W, integral_indicator hSm, integral_indicator hSm]
    by_cases hw : w = 0
    · subst hw
      have hZ0 := ae_eq_zero_of_map hZ hZl
      by_cases hv : v = 0
      · subst hv
        have hD0 := ae_eq_zero_of_map hD hDl
        simp only [NNReal.coe_zero, add_zero, div_zero, zero_mul]
        rw [setIntegral_congr_ae hSm (hD0.mono fun ω h _ ↦ h)]
        simp
      · have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
        simp only [NNReal.coe_zero, add_zero, div_self hv', one_mul]
        refine setIntegral_congr_ae hSm (hZ0.mono fun ω h _ ↦ ?_)
        simp only [hWdef, h, Pi.zero_apply, add_zero]
    · have hce := MetaMathlibExt.condExp_ae_eq_of_affine_add_gaussianReal hD hZ hind (m := 0) hw
        hDl hZl 0 1
      have hmeasW : Measurable (fun ω ↦ 0 + 1 * D ω + Z ω) :=
        (measurable_const.add (measurable_const.mul hD)).add hZ
      have hm : MeasurableSpace.comap (fun ω ↦ 0 + 1 * D ω + Z ω)
          (inferInstance : MeasurableSpace ℝ) ≤ mΩ := hmeasW.comap_le
      have hSmW : MeasurableSet[MeasurableSpace.comap (fun ω ↦ 0 + 1 * D ω + Z ω)
          (inferInstance : MeasurableSpace ℝ)] S := by
        refine ⟨Ioi 0, measurableSet_Ioi, ?_⟩
        ext ω
        simp [hSdef, hWdef]
      rw [← setIntegral_condExp hm hDi hSmW, ← integral_const_mul]
      rw [← integral_indicator hSm, ← integral_indicator hSm]
      refine integral_congr_ae (hce.mono fun ω h ↦ ?_)
      by_cases hω : ω ∈ S
      · simp only [Set.indicator_of_mem hω, h, hWdef]
        ring
      · simp [Set.indicator_of_notMem hω]
  have hB : ∫ ω, (if 0 < W ω then W ω else 0) ∂P = √(v + w) / √(2 * Real.pi) := by
    have hmeas : Measurable (fun x : ℝ ↦ if 0 < x then x else 0) :=
      Measurable.ite measurableSet_Ioi measurable_id measurable_const
    have h := integral_map (μ := P) hWm.aemeasurable hmeas.aestronglyMeasurable
    rw [hWl, integral_ite_pos_gaussianReal] at h
    push_cast at h
    exact h.symm
  rw [hA, hB]
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases eq_or_lt_of_le (add_nonneg v.coe_nonneg w.coe_nonneg : (0 : ℝ) ≤ v + w) with h0 | hpos
  · rw [← h0]
    simp
  · rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hs : 0 < √((v : ℝ) + w) := Real.sqrt_pos.mpr hpos
    have hsq : √((v : ℝ) + w) ^ 2 = v + w := Real.sq_sqrt hpos.le
    field_simp
    rw [hsq]

/-- **If the effects $\Delta_i$ of $m$ ideas are normal with mean $0$ and variance $v$, each is
measured with an independent noise normal with mean $0$ and variance $w$, and an idea is adopted
when its measurement is positive, the mean total gain is $m\,v/\sqrt{2\pi(v + w)}$.** Let
$v, w \ge 0$ and $m$ a natural number, and let $\Delta_i$ and $Z_i$, for $i < m$, be measurable
real random variables on a measure space such that, for every $i$, $\Delta_i$ and $Z_i$ are
independent, $\Delta_i$ is normal with mean $0$ and variance $v$, and $Z_i$ is normal with mean $0$
and variance $w$. Then

$$\mathbb E\Bigl[\sum_{i<m} \Delta_i\,\mathbf 1\{\Delta_i + Z_i > 0\}\Bigr] =
\frac{m\,v}{\sqrt{2\pi(v + w)}},$$

which is $0$ when $v = w = 0$. The ideas need not be independent of each other.

Source: derived here, except that for $m = 1$ the formula is, in law, the case $c = 0$ of the mean
of a normal variable over a selected sample: J. J. Heckman, Sample Selection Bias as a
Specification Error, Econometrica 47(1) (1979), 153-161 (not read; unverified). Background: E. M.
Azevedo, A. Deng, J. L. Montiel Olea, J. Rao and E. G. Weyl, *A/B Testing with Fat Tails*, Journal
of Political Economy 128, 2020 (not read; unverified). -/
theorem integral_gain_of_tests {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v w : ℝ≥0}
    {m : ℕ} {D Z : Fin m → Ω → ℝ} (hD : ∀ i, Measurable (D i)) (hZ : ∀ i, Measurable (Z i))
    (hind : ∀ i, IndepFun (D i) (Z i) P) (hDl : ∀ i, P.map (D i) = gaussianReal 0 v)
    (hZl : ∀ i, P.map (Z i) = gaussianReal 0 w) :
    ∫ ω, ∑ i, (if 0 < D i ω + Z i ω then D i ω else 0) ∂P =
      m * (v / √(2 * Real.pi * (v + w))) := by
  have hint : ∀ i, Integrable (fun ω ↦ if 0 < D i ω + Z i ω then D i ω else 0) P := by
    intro i
    have h : (fun ω ↦ if 0 < D i ω + Z i ω then D i ω else 0) =
        {ω | 0 < D i ω + Z i ω}.indicator (D i) := by
      funext ω
      simp [Set.indicator_apply]
    rw [h]
    exact (integrable_of_map (hD i) (hDl i)).indicator
      (measurableSet_lt measurable_const ((hD i).add (hZ i)))
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp only [fun i ↦ integral_gain_one (hD i) (hZ i) (hind i) (hDl i) (hZl i), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

-- The gain `c m / √(1 + a m)` is strictly increasing on `[0, ∞)` for `c > 0` and `a ≥ 0`.
private theorem strictMonoOn_gainCA {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    StrictMonoOn (fun m : ℝ ↦ c * m / √(1 + a * m)) (Ici 0) := by
  intro m₁ hm₁ m₂ hm₂ hlt
  simp only [mem_Ici] at hm₁ hm₂
  have h1 : 0 < 1 + a * m₁ := by nlinarith
  have h2 : 0 < 1 + a * m₂ := by nlinarith
  have hs1 := Real.sqrt_pos.mpr h1
  have hs2 := Real.sqrt_pos.mpr h2
  rw [div_lt_div_iff₀ hs1 hs2, mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hc
  -- Compare the squares of the two nonnegative sides.
  have hx : 0 ≤ m₁ * √(1 + a * m₂) := mul_nonneg hm₁ hs2.le
  have hy : 0 ≤ m₂ * √(1 + a * m₁) := mul_nonneg hm₂ hs1.le
  refine (pow_lt_pow_iff_left₀ hx hy two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  nlinarith [mul_pos (sub_pos.mpr hlt) (by nlinarith : 0 < m₁ + m₂ + a * m₁ * m₂)]

-- Doubling the number of ideas multiplies the gain `c m / √(1 + a m)` by at least `√2`.
private theorem sqrt_two_mul_gainCA_le {c a m : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hm : 0 ≤ m) :
    √2 * (c * m / √(1 + a * m)) ≤ c * (2 * m) / √(1 + a * (2 * m)) := by
  have h1 : 0 < 1 + a * m := by nlinarith
  have h2 : 0 < 1 + a * (2 * m) := by nlinarith
  have hs1 := Real.sqrt_pos.mpr h1
  have hs2 := Real.sqrt_pos.mpr h2
  rw [← mul_div_assoc, div_le_div_iff₀ hs1 hs2]
  have key : √2 * √(1 + a * (2 * m)) ≤ 2 * √(1 + a * m) := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * √(1 + a * m) = √(4 * (1 + a * m)) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hcm : 0 ≤ c * m := mul_nonneg hc hm
  calc √2 * (c * m) * √(1 + a * (2 * m)) = c * m * (√2 * √(1 + a * (2 * m))) := by ring
    _ ≤ c * m * (2 * √(1 + a * m)) := mul_le_mul_of_nonneg_left key hcm
    _ = c * (2 * m) * √(1 + a * m) := by ring

-- The gain `c m / √(1 + a m)` is at most `c √(m / a)` for `a > 0`.
private theorem gainCA_le {c a m : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hm : 0 ≤ m) :
    c * m / √(1 + a * m) ≤ c * √(m / a) := by
  have h1 : 0 < 1 + a * m := by nlinarith
  have hs1 := Real.sqrt_pos.mpr h1
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [div_le_iff₀ hs1, ← Real.sqrt_mul (div_nonneg hm ha.le)]
  refine (Real.le_sqrt hm (mul_nonneg (div_nonneg hm ha.le) h1.le)).mpr ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith

-- The gain `c m / √(1 + a m)` divided by `√m` tends to `c / √a` for `a > 0`.
private theorem tendsto_gainCA_div_sqrt {c a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℝ ↦ c * m / √(1 + a * m) / √m) atTop (𝓝 (c / √a)) := by
  have hlim : Tendsto (fun m : ℝ ↦ c / √(m⁻¹ + a)) atTop (𝓝 (c / √a)) := by
    have h := (tendsto_inv_atTop_zero.add_const a).sqrt
    rw [zero_add] at h
    exact tendsto_const_nhds.div h (Real.sqrt_pos.mpr ha).ne'
  refine hlim.congr' ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
  have hsm := Real.sqrt_pos.mpr hm
  have hsplit : √(1 + a * m) = √m * √(m⁻¹ + a) := by
    rw [← Real.sqrt_mul hm.le]
    congr 1
    field_simp
  have hsq : √m ^ 2 = m := Real.sq_sqrt hm.le
  have hpos : 0 < √(m⁻¹ + a) := Real.sqrt_pos.mpr (by positivity)
  dsimp only
  rw [hsplit]
  field_simp
  rw [hsq]

/-- **For $N > 0$, the mean total gain $G(m) = m\sigma^2/\sqrt{2\pi(\sigma^2 + s^2 m/N)}$ of $m$
ideas tested on $N/m$ users each satisfies $G(2m) \ge \sqrt2\,G(m)$ for $m \ge 0$; it is strictly
increasing on $[0, \infty)$ if $\sigma \ne 0$, it equals $cm/\sqrt{1 + rm/N}$ with
$c = \sigma/\sqrt{2\pi}$ and $r = s^2/\sigma^2$ if $\sigma > 0$, and if $s \ne 0$ then
$G(m) \le \sigma^2\sqrt{mN/(2\pi s^2)}$ and $G(m)/\sqrt m \to \sigma^2\sqrt{N/(2\pi s^2)}$ as
$m \to \infty$.** Let $\sigma$, $s$ and $N > 0$ be real numbers and let
$G(m) = m\,\sigma^2/\sqrt{2\pi(\sigma^2 + s^2 m/N)}$ for real $m$. Then:

1. if $\sigma > 0$, then $G(m) = c\,m/\sqrt{1 + rm/N}$ for every $m$, with
   $c = \sigma/\sqrt{2\pi}$ and $r = s^2/\sigma^2$;
2. $\sqrt2\,G(m) \le G(2m)$ for every $m \ge 0$;
3. if $\sigma \ne 0$, then $G$ is strictly increasing on $[0, \infty)$;
4. if $s \ne 0$, then $G(m) \le \sigma^2\sqrt{mN/(2\pi s^2)}$ for every $m \ge 0$; for
   $\sigma > 0$ the bound is $c\sqrt{mN/r}$;
5. if $s \ne 0$, then $G(m)/\sqrt m \to \sigma^2\sqrt{N/(2\pi s^2)}$ as $m \to \infty$; for
   $\sigma > 0$ the limit is $c\sqrt{N/r}$.

Source: derived here. Background: E. M. Azevedo, A. Deng, J. L. Montiel Olea, J. Rao and E. G.
Weyl, *A/B Testing with Fat Tails*, Journal of Political Economy 128, 2020 (not read;
unverified). -/
theorem totalGain_spec {σ s N : ℝ} (hN : 0 < N) :
    (0 < σ → ∀ m, totalGain σ s N m = σ / √(2 * Real.pi) * m / √(1 + s ^ 2 / σ ^ 2 * m / N)) ∧
    (∀ m, 0 ≤ m → √2 * totalGain σ s N m ≤ totalGain σ s N (2 * m)) ∧
    (σ ≠ 0 → StrictMonoOn (totalGain σ s N) (Ici 0)) ∧
    (s ≠ 0 → ∀ m, 0 ≤ m → totalGain σ s N m ≤ σ ^ 2 * √(m * N / (2 * Real.pi * s ^ 2))) ∧
    (s ≠ 0 → Tendsto (fun m ↦ totalGain σ s N m / √m) atTop
      (𝓝 (σ ^ 2 * √(N / (2 * Real.pi * s ^ 2))))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases eq_or_ne σ 0 with h0 | hσ0
  · -- With `σ = 0` the gain is `0`.
    subst h0
    have hz : ∀ m, totalGain 0 s N m = 0 := fun m ↦ by simp [totalGain]
    refine ⟨fun h ↦ absurd h (lt_irrefl 0), fun m _ ↦ by simp [hz], fun h ↦ absurd rfl h,
      fun _ m _ ↦ by simp [hz], fun _ ↦ ?_⟩
    simp only [hz, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact tendsto_const_nhds
  -- Otherwise the gain is `c m / √(1 + a m)` with `c = |σ| / √(2π)` and `a = s² / (σ² N)`.
  have hσa : 0 < |σ| := abs_pos.mpr hσ0
  have hσ2 : 0 < σ ^ 2 := by positivity
  set c := |σ| / √(2 * Real.pi) with hc
  set a := s ^ 2 / σ ^ 2 / N with ha
  have hc0 : 0 < c := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hform : ∀ m, totalGain σ s N m = c * m / √(1 + a * m) := by
    intro m
    have hfac : 2 * Real.pi * (σ ^ 2 + s ^ 2 * m / N) = (2 * Real.pi) * σ ^ 2 * (1 + a * m) := by
      rw [ha]
      field_simp
    rw [totalGain, hfac, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq_eq_abs, hc, ← sq_abs σ]
    have hs2 : 0 < √(2 * Real.pi) := by positivity
    rcases eq_or_ne (√(1 + a * m)) 0 with hz | hz
    · simp [hz]
    · field_simp
  -- The square root `√(m / a)` in the bound, rewritten with `σ` and `s`.
  have hroot : ∀ x, s ≠ 0 → c * √(x / a) = σ ^ 2 * √(x * N / (2 * Real.pi * s ^ 2)) := by
    intro x hs
    have e1 : c * √(x / a) = |σ| * √(x / a / (2 * Real.pi)) := by
      rw [hc, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      ring
    have e2 : σ ^ 2 * √(x * N / (2 * Real.pi * s ^ 2)) =
        |σ| * √(σ ^ 2 * (x * N / (2 * Real.pi * s ^ 2))) := by
      rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq_eq_abs, ← mul_assoc, ← sq, sq_abs]
    rw [e1, e2]
    congr 2
    rw [ha]
    field_simp
  refine ⟨fun hσp m ↦ ?_, fun m hm ↦ ?_, fun _ ↦ ?_, fun hs m hm ↦ ?_, fun hs ↦ ?_⟩
  · rw [hform, hc, abs_of_pos hσp, ha]
    congr 3
    ring
  · rw [hform, hform]
    exact sqrt_two_mul_gainCA_le hc0.le ha0 hm
  · intro m₁ hm₁ m₂ hm₂ hlt
    rw [hform, hform]
    exact strictMonoOn_gainCA hc0 ha0 hm₁ hm₂ hlt
  · have ha' : 0 < a := by positivity
    rw [hform, ← hroot m hs]
    exact gainCA_le hc0.le ha' hm
  · have ha' : 0 < a := by positivity
    have h := tendsto_gainCA_div_sqrt (c := c) ha'
    have hlim : c / √a = σ ^ 2 * √(N / (2 * Real.pi * s ^ 2)) := by
      rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_eq_one_div, hroot 1 hs, one_mul]
    rw [hlim] at h
    exact h.congr fun m ↦ by rw [hform]

-- With `u = √(1 + r m / N)`, the net gain is `N / r` times `c (u - 1/u) - k (u² - 1)`.
private theorem netGain_eq {c k r N m : ℝ} (hr : 0 < r) (hN : 0 < N) (hm : 0 ≤ m) :
    netGain c k r N m = N / r * (c * (√(1 + r * m / N) - (√(1 + r * m / N))⁻¹) -
      k * (√(1 + r * m / N) ^ 2 - 1)) := by
  have h1 : 0 < 1 + r * m / N := by positivity
  rw [netGain]
  set u := √(1 + r * m / N) with hu
  have hs : 0 < u := Real.sqrt_pos.mpr h1
  have hsq : u ^ 2 = 1 + r * m / N := Real.sq_sqrt h1.le
  have key : u - u⁻¹ = r * m / N / u := by
    rw [eq_div_iff hs.ne', sub_mul, inv_mul_cancel₀ hs.ne', ← sq, hsq]
    ring
  rw [hsq, key]
  field_simp
  ring

-- If `u₀ > 0` satisfies `c (u₀² + 1) = 2 k u₀³` with `c, k > 0`, then
-- `c (u - 1/u) - k (u² - 1)` is largest at `u₀` among all `u > 0`, and only there.
private theorem gap_eq_sq_mul {c k u₀ u : ℝ} (hu₀ : 0 < u₀) (hu : 0 < u)
    (hstat : c * (u₀ ^ 2 + 1) = 2 * k * u₀ ^ 3) :
    (c * (u₀ - u₀⁻¹) - k * (u₀ ^ 2 - 1)) - (c * (u - u⁻¹) - k * (u ^ 2 - 1)) =
      (u₀ - u) ^ 2 * (c / (u * u₀ ^ 2) + k) := by
  have h : (c * (u₀ - u₀⁻¹) - k * (u₀ ^ 2 - 1)) - (c * (u - u⁻¹) - k * (u ^ 2 - 1)) -
      (u₀ - u) ^ 2 * (c / (u * u₀ ^ 2) + k) =
        (u₀ - u) * (c * (u₀ ^ 2 + 1) - 2 * k * u₀ ^ 3) / u₀ ^ 2 := by
    field_simp
    ring
  rw [hstat, sub_self, mul_zero, zero_div] at h
  linarith

/-- **With a price $k > 0$ per tested idea, the net gain $cm/\sqrt{1 + rm/N} - km$ ($r, N > 0$,
$m \ge 0$) is largest only at $m = 0$ if $k \ge c$, and only at $m = tN/r$ if $k < c$, where
$t > 0$ satisfies $c(2 + t) = 2k(1 + t)^{3/2}$ and depends only on $c$ and $k$.** Let $c$ and
$k > 0$ be real numbers, and for real $r, N > 0$ and $m \ge 0$ let
$F(m) = cm/\sqrt{1 + rm/N} - km$. Then:

1. if $c \le k$, then for all $r, N > 0$ and $m \ge 0$, $F(m') \le F(m)$ for every $m' \ge 0$ if
   and only if $m = 0$;
2. if $k < c$, there is $t > 0$ with $c(2 + t) = 2k(1 + t)\sqrt{1 + t}$ such that for all
   $r, N > 0$ and $m \ge 0$, $F(m') \le F(m)$ for every $m' \ge 0$ if and only if $m = tN/r$.

Source: derived here. Background: E. M. Azevedo, A. Deng, J. L. Montiel Olea, J. Rao and E. G.
Weyl, *A/B Testing with Fat Tails*, Journal of Political Economy 128, 2020 (not read;
unverified). -/
theorem netGain_max_iff {c k : ℝ} (hk : 0 < k) :
    (c ≤ k → ∀ r N : ℝ, 0 < r → 0 < N → ∀ m, 0 ≤ m →
      ((∀ m', 0 ≤ m' → netGain c k r N m' ≤ netGain c k r N m) ↔ m = 0)) ∧
    (k < c → ∃ t : ℝ, 0 < t ∧ c * (2 + t) = 2 * k * (1 + t) * √(1 + t) ∧
      ∀ r N : ℝ, 0 < r → 0 < N → ∀ m, 0 ≤ m →
        ((∀ m', 0 ≤ m' → netGain c k r N m' ≤ netGain c k r N m) ↔ m = t * N / r)) := by
  refine ⟨fun hck r N hr hN m hm ↦ ?_, fun hkc ↦ ?_⟩
  · -- Every positive number of ideas loses.
    have hneg : ∀ m', 0 < m' → netGain c k r N m' < 0 := by
      intro m' hm'
      have h1 : 1 < 1 + r * m' / N := by
        have : 0 < r * m' / N := by positivity
        linarith
      have hs : 1 < √(1 + r * m' / N) := (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact h1)
      have hlt : c / √(1 + r * m' / N) < k := by
        rcases le_or_gt c 0 with hc | hc
        · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hc (by positivity)) hk
        · rw [div_lt_iff₀ (by linarith)]
          nlinarith
      have : netGain c k r N m' = m' * (c / √(1 + r * m' / N) - k) := by
        rw [netGain]
        ring
      rw [this]
      exact mul_neg_of_pos_of_neg hm' (by linarith)
    have h0 : netGain c k r N 0 = 0 := by simp [netGain]
    constructor
    · intro hmax
      by_contra hne
      have := hmax 0 le_rfl
      rw [h0] at this
      exact absurd (hneg m (lt_of_le_of_ne hm (Ne.symm hne))) (not_lt.mpr this)
    · rintro rfl m' hm'
      rw [h0]
      rcases eq_or_lt_of_le hm' with h | h
      · rw [← h, h0]
      · exact (hneg m' h).le
  · have hc : 0 < c := hk.trans hkc
    -- A root `u₀ > 1` of `2 k u³ - c u² - c`.
    obtain ⟨u₀, hu₀, hroot⟩ : ∃ u₀, u₀ ∈ Ioo 1 (1 + c / k) ∧
        2 * k * u₀ ^ 3 - c * u₀ ^ 2 - c = 0 := by
      have hcont : ContinuousOn (fun u : ℝ ↦ 2 * k * u ^ 3 - c * u ^ 2 - c) (Icc 1 (1 + c / k)) :=
        by fun_prop
      have hle : (1 : ℝ) ≤ 1 + c / k := by
        have : 0 < c / k := by positivity
        linarith
      have h1 : 2 * k * 1 ^ 3 - c * 1 ^ 2 - c < 0 := by linarith
      have h2 : 0 < 2 * k * (1 + c / k) ^ 3 - c * (1 + c / k) ^ 2 - c := by
        set U := 1 + c / k with hU
        have hU1 : 1 ≤ U := hle
        have hkU : k * U = k + c := by
          rw [hU]
          field_simp
        nlinarith [mul_le_mul_of_nonneg_left hU1 (sq_nonneg U)]
      exact intermediate_value_Ioo hle hcont ⟨h1, h2⟩
    have hu₀1 : 1 < u₀ := hu₀.1
    have hu₀0 : 0 < u₀ := by linarith
    have hstat : c * (u₀ ^ 2 + 1) = 2 * k * u₀ ^ 3 := by linarith
    refine ⟨u₀ ^ 2 - 1, by nlinarith, ?_, fun r N hr hN m hm ↦ ?_⟩
    · rw [show 1 + (u₀ ^ 2 - 1) = u₀ ^ 2 by ring, Real.sqrt_sq hu₀0.le]
      linear_combination hstat
    · -- The value at `u₀` bounds every net gain.
      set H : ℝ → ℝ := fun u ↦ c * (u - u⁻¹) - k * (u ^ 2 - 1) with hH
      have hu : ∀ m', 0 ≤ m' → 0 < √(1 + r * m' / N) := fun m' hm' ↦
        Real.sqrt_pos.mpr (by positivity)
      have hle : ∀ u, 0 < u → H u ≤ H u₀ := by
        intro u hu'
        have h := gap_eq_sq_mul hu₀0 hu' hstat
        have : 0 ≤ (u₀ - u) ^ 2 * (c / (u * u₀ ^ 2) + k) := by positivity
        simp only [hH]
        linarith
      have hNr : 0 < N / r := by positivity
      have hopt : √(1 + r * ((u₀ ^ 2 - 1) * N / r) / N) = u₀ := by
        rw [show 1 + r * ((u₀ ^ 2 - 1) * N / r) / N = u₀ ^ 2 by field_simp; ring,
          Real.sqrt_sq hu₀0.le]
      have hmopt : 0 ≤ (u₀ ^ 2 - 1) * N / r := by
        have : 0 ≤ u₀ ^ 2 - 1 := by nlinarith
        positivity
      have hval : netGain c k r N ((u₀ ^ 2 - 1) * N / r) = N / r * H u₀ := by
        rw [netGain_eq hr hN hmopt, hopt]
      constructor
      · intro hmax
        have h1 := hmax _ hmopt
        rw [hval, netGain_eq hr hN hm] at h1
        have h2 := hle _ (hu m hm)
        have heq : H (√(1 + r * m / N)) = H u₀ := by
          have := (mul_le_mul_iff_of_pos_left hNr).mp h1
          exact le_antisymm h2 this
        have hsub := gap_eq_sq_mul hu₀0 (hu m hm) hstat
        have hzero : (u₀ - √(1 + r * m / N)) ^ 2 * (c / (√(1 + r * m / N) * u₀ ^ 2) + k) = 0 := by
          rw [← hsub]
          simp only [hH] at heq
          linarith
        have hpos : 0 < c / (√(1 + r * m / N) * u₀ ^ 2) + k := by
          have := hu m hm
          positivity
        have hsq : u₀ = √(1 + r * m / N) := by
          have := (mul_eq_zero.mp hzero).resolve_right hpos.ne'
          nlinarith [sq_nonneg (u₀ - √(1 + r * m / N))]
        have h1rm : 0 ≤ 1 + r * m / N := by positivity
        have := congrArg (· ^ 2) hsq
        simp only [Real.sq_sqrt h1rm] at this
        field_simp
        rw [this]
        field_simp
        ring
      · rintro rfl m' hm'
        rw [hval, netGain_eq hr hN hm']
        exact mul_le_mul_of_nonneg_left (hle _ (hu m' hm')) hNr.le

end Cslib.MachineLearning.Bandit.ManyShortTests
