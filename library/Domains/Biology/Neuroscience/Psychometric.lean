/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import MathlibExt.Probability.Density.DistributionFunction

/-!
# Discrimination at a fixed performance level

The probability of choosing the target in a two-alternative comparison admits a
threshold normalization invariant under gain and noise-scale changes. The normalized
response and the transducer contribution to the Weibull slope have linear limits at
regular pedestals.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace Domains.Biology.Neuroscience.Psychometric

private theorem correct_probability {ρ : ℝ → ℝ≥0∞} (hm : Measurable ρ) (he : Function.Even ρ)
    [IsProbabilityMeasure (volume.withDensity ρ)] (z : ℝ) :
    (volume.withDensity ρ).real {w | 0 < z + w} = cdf (volume.withDensity ρ) z := by
  have h := setLIntegral_map (μ := volume) (measurableSet_Iio (a := z)) hm
    (measurable_neg : Measurable (Neg.neg : ℝ → ℝ))
  rw [Measure.map_neg_eq_self] at h
  have hs : {w | 0 < z + w} = Neg.neg ⁻¹' Iio z := by
    ext w
    change 0 < z + w ↔ -w < z
    constructor <;> intro hw <;> linarith
  rw [cdf_eq_real, ← measureReal_congr Iio_ae_eq_Iic, hs, measureReal_def, measureReal_def,
    withDensity_apply _ (measurable_neg measurableSet_Iio),
    withDensity_apply _ measurableSet_Iio, h]
  simp only [he _]

private theorem fine_threshold {f : ℝ → ℝ} {x a : ℝ} (hd : HasDerivAt f a x) (ha : 0 < a) :
    (∀ s : ℝ, Tendsto (fun t => (f (x + s * t) - f x) / (f (x + t) - f x))
      (𝓝[>] 0) (𝓝 s)) ∧
    (∀ g : ℝ → ℝ, (∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) → ContinuousAt g x →
      Tendsto (fun t => g (x + t) * t / (f (x + t) - f x)) (𝓝[>] 0) (𝓝 1)) := by
  have den : Tendsto (fun t => (f (x + t) - f x) / t) (𝓝[>] 0) (𝓝 a) := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using hd.tendsto_slope_zero_right
  constructor
  · intro s
    have inner := (((hasDerivAt_id' (0 : ℝ)).const_mul s).const_add x)
    have h := (show HasDerivAt f a (x + s * 0) by simpa using hd).comp 0 inner
    have num : Tendsto (fun t => (f (x + s * t) - f x) / t) (𝓝[>] 0) (𝓝 (a * s)) := by
      simpa only [Function.comp_apply, zero_add, add_zero, mul_zero, mul_one, div_eq_inv_mul,
        smul_eq_mul] using h.tendsto_slope_zero_right
    have lim := num.div den ha.ne'
    rw [mul_div_cancel_left₀ _ ha.ne'] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_div_div_cancel_right₀ (ne_of_gt ht) _ _
  · intro g hg hc
    have hx : Tendsto (fun t => x + t) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have H : ContinuousAt (fun t : ℝ => x + t) 0 := by fun_prop
      simpa only [add_zero] using H.continuousWithinAt (s := Ioi 0) |>.tendsto
    have lim := (hc.tendsto.comp hx).div den ha.ne'
    rw [(hg.self_of_nhds).unique hd, div_self ha.ne'] at lim
    exact lim.congr' (Eventually.of_forall fun t => div_div_eq_mul_div _ _ _)

private theorem power_examples :
    (StrictMono (fun t : ℝ => t ^ 3) ∧ HasDerivAt (fun t : ℝ => t ^ 3) 0 0 ∧
      ¬ Tendsto (fun t : ℝ => deriv (fun u => u ^ 3) t * t / t ^ 3) (𝓝[>] 0) (𝓝 1)) ∧
    (let r := fun t : ℝ => √t - √(-t)
     StrictMono r ∧ r 0 = 0 ∧ Tendsto (fun t => r t / t) (𝓝[≠] 0) atTop ∧
       ¬ Tendsto (fun t => deriv r t * t / r t) (𝓝[>] 0) (𝓝 1)) := by
  let r := fun t : ℝ => √t - √(-t)
  have hr {t : ℝ} (ht : 0 ≤ t) : r t = √t := by
    simp [r, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht)]
  have hl {t : ℝ} (ht : t ≤ 0) : r t = -√(-t) := by
    simp [r, Real.sqrt_eq_zero_of_nonpos ht]
  refine ⟨⟨Odd.strictMono_pow (show Odd 3 from ⟨1, rfl⟩),
    by simpa using hasDerivAt_pow 3 (0 : ℝ), ?_⟩, ?_, by simp, ?_, ?_⟩
  · intro h
    have he : (fun t : ℝ => deriv (fun u => u ^ 3) t * t / t ^ 3) =ᶠ[𝓝[>] 0] fun _ => 3 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [(hasDerivAt_pow 3 t).deriv]
      norm_num
      field_simp
    have := tendsto_nhds_unique (h.congr' he) tendsto_const_nhds
    norm_num at this
  · change StrictMono r
    intro a b hab
    rcases le_or_gt 0 a with ha | ha
    · rw [hr ha, hr (ha.trans hab.le)]
      exact Real.sqrt_lt_sqrt ha hab
    rcases le_or_gt b 0 with hb | hb
    · rw [hl (hab.le.trans hb), hl hb]
      exact neg_lt_neg (Real.sqrt_lt_sqrt (neg_nonneg.mpr hb) (neg_lt_neg hab))
    rw [hl ha.le, hr hb.le]
    exact lt_of_le_of_lt (neg_nonpos.mpr (Real.sqrt_nonneg _)) (Real.sqrt_pos.mpr hb)
  · have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (Real.continuous_sqrt.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_pos.2 ht
    change Tendsto (fun t => r t / t) (𝓝[≠] 0) atTop
    apply ((tendsto_inv_nhdsGT_zero.comp hs).comp tendsto_abs_nhdsNE_zero).congr'
    have hdiv {t : ℝ} (ht : 0 < t) : (√t)⁻¹ = √t / t := by
      have hp := Real.sqrt_pos.mpr ht
      field_simp
      exact (Real.sq_sqrt ht.le).symm
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply]
    rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h | h
    · rw [abs_of_neg h, hl h.le, hdiv (neg_pos.mpr h), div_neg, neg_div]
    · rw [abs_of_pos h, hr h.le, hdiv h]
  · intro h
    have he : (fun t => deriv r t * t / r t) =ᶠ[𝓝[>] 0] fun _ => 1 / 2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have heq : r =ᶠ[𝓝 t] Real.sqrt := by
        filter_upwards [lt_mem_nhds ht'] with u hu using hr (le_of_lt hu)
      have hp := Real.sqrt_pos.mpr ht'
      rw [heq.deriv_eq, hr ht'.le, (Real.hasDerivAt_sqrt ht'.ne').deriv]
      field_simp
      exact (Real.sq_sqrt ht'.le).symm
    have := tendsto_nhds_unique (h.congr' he) tendsto_const_nhds
    norm_num at this

/-- Let $f$ be a strictly increasing real transducer, $x$ the pedestal, $D_f(d)=f(x+d)-f(x)$,
$G$ the CDF of noise with even probability density $ρ$, and $P(d)$ the probability that
$D_f(d)$ plus the noise is positive. Then $P$ is nondecreasing, $P(0)=1/2$, and
$P(d)=G(D_f(d))$. At a positive threshold $θ$ with $P(θ)=p$, the inverse value used here
is the particular preimage $q=D_f(θ)$ of $p$, even if $G$ has a plateau. The performance
range $1/2<p<1$ specifies the task but is not needed for the identities.

For $d≥0$, $P(d)=G(q D_f(d)/D_f(θ))$. This expression is unchanged when $f$ is multiplied
by a positive gain, or when $G(z)$ becomes $G(z/k)$ and $q$ becomes $kq$ for $k>0$.
At $x=f(0)=0$ the ratio is $f(d)/f(θ)$. With $q$ fixed and $t$ tending to zero from above,
if $f'(x)>0$ exists, $D_f(st)/D_f(t)$ tends to $s$ for each $s≥0$ and the normalized
probability tends to $G(qs)$. If the derivative exists nearby and is continuous at $x$,
the Weibull transducer factor $f'(x+t)t/D_f(t)$ tends to one. At zero pedestal this last
limit fails for two strictly increasing transducers: the cube, with derivative zero, and
the odd extension of the square root, with infinite slope. The restrictions to nonnegative
increments and ratios describe the discrimination task, not a restriction of the algebra.

Source: [K. A. May and J. A. Solomon, *Four theorems on the psychometric function*
(Eqs. (3)–(6), (11), (14), (17) and
Theorems 1–3) (not read; unverified)][maySolomon2013psychometric].
-/
public theorem threshold_normalization (ρ : ℝ → ℝ≥0∞) (hm : Measurable ρ) (he : Function.Even ρ)
    [IsProbabilityMeasure (volume.withDensity ρ)] (f : ℝ → ℝ) (hf : StrictMono f) (x : ℝ) :
    let μ := volume.withDensity ρ
    let G : ℝ → ℝ := cdf μ
    let D := fun (u : ℝ → ℝ) (d : ℝ) => u (x + d) - u x
    let P := fun d => μ.real {w | 0 < D f d + w}
    let N := fun (H u : ℝ → ℝ) (q t d : ℝ) => H (q * (D u d / D u t))
    (∀ d, P d = G (D f d)) ∧ P 0 = 1 / 2 ∧ Monotone P ∧
    (∀ θ p : ℝ, 0 < θ → p ∈ Ioo (1 / 2) 1 → P θ = p →
      let q := D f θ
      G q = p ∧
      (∀ d : ℝ, 0 ≤ d → P d = N G f q θ d ∧
        (∀ k : ℝ, 0 < k → N G (fun y => k * f y) q θ d = N G f q θ d ∧
          G (k * q / k) = p ∧ N (fun z => G (z / k)) f (k * q) θ d = N G f q θ d) ∧
        (x = 0 → f 0 = 0 → P d = G (q * (f d / f θ)))) ∧
      (∀ a : ℝ, HasDerivAt f a x → 0 < a →
        (∀ s : ℝ, 0 ≤ s → Tendsto (fun t => D f (s * t) / D f t) (𝓝[>] 0) (𝓝 s) ∧
          Tendsto (fun t => N G f q t (s * t)) (𝓝[>] 0) (𝓝 (G (q * s)))) ∧
        (∀ g : ℝ → ℝ, (∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) → ContinuousAt g x →
          Tendsto (fun t => g (x + t) * t / D f t) (𝓝[>] 0) (𝓝 1)))) ∧
    (StrictMono (fun t : ℝ => t ^ 3) ∧ HasDerivAt (fun t : ℝ => t ^ 3) 0 0 ∧
      ¬ Tendsto (fun t : ℝ => deriv (fun u => u ^ 3) t * t / t ^ 3) (𝓝[>] 0) (𝓝 1)) ∧
    (let r := fun t : ℝ => √t - √(-t)
     StrictMono r ∧ r 0 = 0 ∧ Tendsto (fun t => r t / t) (𝓝[≠] 0) atTop ∧
       ¬ Tendsto (fun t => deriv r t * t / r t) (𝓝[>] 0) (𝓝 1)) := by
  intro μ G D P N
  have hP (d : ℝ) : P d = G (D f d) := correct_probability hm he _
  refine ⟨hP, ?_, ?_, ?_, power_examples⟩
  · have h := correct_probability hm he 0
    have hs : {w : ℝ | 0 < 0 + w} = (Iic (0 : ℝ))ᶜ := by ext; simp
    rw [hs, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real] at h
    rw [hP, show D f 0 = 0 by simp [D]]
    change cdf (volume.withDensity ρ) 0 = 1 / 2
    linarith
  · intro a b hab
    rw [hP, hP]
    exact (cdf μ).mono (sub_le_sub (hf.monotone (by gcongr : x + a ≤ x + b)) le_rfl)
  · intro θ p hθ _hp hθp q
    have hq : G q = p := (hP θ).symm.trans hθp
    have hpos : 0 < D f θ := sub_pos.mpr (hf (lt_add_of_pos_right x hθ))
    refine ⟨hq, ?_, ?_⟩
    · intro d _hd
      have hn : P d = N G f q θ d := by
        rw [hP]
        exact congrArg G (mul_div_cancel₀ (D f d) hpos.ne').symm
      refine ⟨hn, ?_, ?_⟩
      · intro k hk
        refine ⟨?_, by rwa [mul_div_cancel_left₀ _ hk.ne'], ?_⟩
        · simp only [N, D, ← mul_sub, mul_div_mul_left _ _ hk.ne']
        · simp only [N, mul_assoc, mul_div_cancel_left₀ _ hk.ne']
      · intro hx hf0
        rw [hn]
        simp only [N, D, hx, hf0, zero_add, sub_zero]
    · intro a hd ha
      obtain ⟨hr, hb⟩ := fine_threshold hd ha
      refine ⟨?_, hb⟩
      intro s _hs
      have hc : Continuous G := CDIS.continuous_cdf_of_measure_singleton (μ := μ)
        (fun _ => measure_singleton _)
      exact ⟨hr s, (hc.tendsto (q * s)).comp ((hr s).const_mul q)⟩

end Domains.Biology.Neuroscience.Psychometric
