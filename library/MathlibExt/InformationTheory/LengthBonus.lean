/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Geometric
import MathlibExt.InformationTheory.DonskerVaradhan

/-! # A bonus per token against a KL penalty: when the objective is unbounded

Reward models often like long answers a little more. A policy is tuned with such a reward and a
penalty $\beta$ times its Kullback–Leibler divergence from a reference policy. How much longer do
the answers become?

The number of tokens before the end of an answer is a natural number $n$. At each step the
reference ends the answer with probability $p$ and writes one more token otherwise, so its law of
$n$ is geometric, with masses $(1 - p)^n p$ and mean $(1 - p)/p$. The reward pays a bonus $b$ per
token, and a law $\mu$ of $n$ has the value
$V(\mu) = b\, \mathbb E_\mu n - \beta\, \mathrm{KL}(\mu \,\|\, \mathrm{ref})$.

* `gibbs_value`: for any probability $\nu$, any reward $r$ and $\beta > 0$, the value
  $\mathbb E_\mu r - \beta\, \mathrm{KL}(\mu \,\|\, \nu)$ is at most
  $\beta \log \int e^{r/\beta}\,d\nu$ when this integral is finite, and the law tilted by $r/\beta$
  attains it when $r$ has a finite mean under it. When the integral is infinite and $r$ is
  measurable and $\nu$-integrable, the laws tilted by the truncated rewards $\min(r, N)/\beta$ have
  values that exceed every bound as $N$ grows.
* `geometric_length_bonus`: with the geometric reference, the best law is geometric with ratio
  $q = (1 - p)e^{b/\beta}$ when $q < 1$, of mean $q/(1 - q)$; when $q \ge 1$ the objective is
  unbounded and no law is best.
* `tendsto_mean_length`: for $b > 0$ and $0 < p < 1$, $q < 1$ exactly when
  $\beta > b/\log(1/(1 - p))$, and the mean length $q/(1 - q)$ tends to infinity as $\beta$
  decreases to this threshold.

**Reading.** A bonus that looks small per token acts like a change of the probability to go on: the
best law goes on with probability $(1 - p)e^{b/\beta}$ instead of $1 - p$, as long as this is below
$1$. For a reference with $99$ tokens on average ($p = 1/100$) and $b = 0.01$ per token, the
threshold is $\beta \approx 0.995$; the mean length of the best law is about $197.5$ at
$\beta = 2$, $582$ at $\beta = 1.2$ and $6695$ at $\beta = 1.01$, and at $\beta = 0.9$ there is no
best law (computed numerically). At the threshold and below it the objective has no maximum. A
limit on the length gives one back: among the laws on $\{0, \dots, N\}$, with the same reference,
the best one is proportional to $q^n$, which increases with $n$ when $q > 1$, so that its mass
piles up near the limit (not formalized). Nothing is claimed on real reward models or on training.

The divergences are those of the laws, taken as real numbers, and the laws considered have finite
divergence and a finite mean reward.

## References

* P. Singhal, T. Goyal, J. Xu and G. Durrett, *A Long Way to Go: Investigating Length Correlations
  in RLHF*, 2023 (not read; unverified)
* S. R. S. Varadhan, *Large Deviations*, NYU lecture notes, 2010 (not read; unverified)
* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023 (not read;
  unverified)
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024 (not
  read; unverified)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal

namespace MathlibExt.InformationTheory.LengthBonus

variable {α : Type*} {mα : MeasurableSpace α}

-- The divergence of a tilt from the reference, for an unbounded exponent that is integrable under
-- the tilt: `KL(ν_f ‖ ν) = ∫ f dν_f - log ∫ e^f dν`.
private theorem klDiv_tilted_left {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Integrable (fun x ↦ exp (f x)) ν) (hfτ : Integrable f (ν.tilted f)) :
    klDiv (ν.tilted f) ν ≠ ⊤ ∧
      (klDiv (ν.tilted f) ν).toReal = ∫ x, f x ∂(ν.tilted f) - log (∫ x, exp (f x) ∂ν) := by
  have hτ : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hf
  have hac := tilted_absolutelyContinuous ν f
  have hllr : llr (ν.tilted f) ν =ᵐ[ν.tilted f] fun x ↦ f x - log (∫ x, exp (f x) ∂ν) :=
    hac.ae_le (log_rnDeriv_tilted_left_self hf)
  have hint : Integrable (llr (ν.tilted f) ν) (ν.tilted f) :=
    (integrable_congr hllr).2 (hfτ.sub (integrable_const _))
  refine ⟨klDiv_ne_top_iff.2 ⟨hac, hint⟩, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
    integral_sub hfτ (integrable_const _)]
  simp

-- The divergence from a tilt: `KL(μ ‖ ν_f) = KL(μ ‖ ν) - ∫ f dμ + log ∫ e^f dν`.
private theorem klDiv_tilted_right {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → ℝ} (hμ : klDiv μ ν ≠ ⊤) (hfμ : Integrable f μ)
    (hf : Integrable (fun x ↦ exp (f x)) ν) :
    klDiv μ (ν.tilted f) ≠ ⊤ ∧ (klDiv μ (ν.tilted f)).toReal =
      (klDiv μ ν).toReal - ∫ x, f x ∂μ + log (∫ x, exp (f x) ∂ν) := by
  have hτ : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hf
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hμ
  have hac' : μ ≪ ν.tilted f := hac.trans (absolutelyContinuous_tilted hf)
  refine ⟨klDiv_ne_top_iff.2 ⟨hac', integrable_llr_tilted_right hac hfμ hint hf⟩, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac' (by simp), toReal_klDiv_of_measure_eq hac (by simp),
    integral_llr_tilted_right hac hfμ hf hint]

/-- **For a probability $\nu$, a reward $r$ and $\beta > 0$, no law $\mu$ of finite divergence and
finite mean reward has $\mathbb E_\mu r - \beta\,\mathrm{KL}(\mu \| \nu)$ above $\beta \log \int
e^{r/\beta}\,d\nu$ when this integral is finite, the tilted law attains it, and only it, when its
mean reward is finite, and when the integral is infinite, for $r$ measurable and $\nu$-integrable,
the laws tilted by truncated rewards have values that grow without bound.** Let $\nu$ be a
probability measure, $r$ a real function and $\beta > 0$. For a probability measure $\mu$ let
$V(\mu) = \int r\,d\mu - \beta\, \mathrm{KL}(\mu \,\|\, \nu)$, the Kullback–Leibler divergence taken
as a real number. For a function $g$ with $e^g$ $\nu$-integrable, the tilted law $\nu_g$ has the
density $e^g / \int e^g\,d\nu$ with respect to $\nu$. If $e^{r/\beta}$ is $\nu$-integrable, let $Z =
\int e^{r/\beta}\,d\nu$. Then:

1. if $e^{r/\beta}$ is $\nu$-integrable, every probability measure $\mu$ with $\mathrm{KL}(\mu
   \,\|\, \nu) < \infty$ and $r$ $\mu$-integrable has $V(\mu) \le \beta \log Z$;
2. if moreover $r$ is integrable under $\nu_{r/\beta}$, then $\mathrm{KL}(\nu_{r/\beta} \,\|\, \nu)
   < \infty$ and $V(\nu_{r/\beta}) = \beta \log Z$, and a probability measure $\mu$ as in item 1 has
   $V(\mu) = \beta \log Z$ only if $\mu = \nu_{r/\beta}$;
3. if $r$ is measurable and $\nu$-integrable, then for every real $N$ the law $\nu_N$ tilted by
   $\min(r, N)/\beta$ has finite divergence from $\nu$, $r$ is integrable under it, and $V(\nu_N)
   \ge \beta \log \int e^{\min(r, N)/\beta}\,d\nu$;
4. if $r$ is measurable, then for every real $M$ such that $e^{r/\beta}$ is not $\nu$-integrable or
   $M < \beta \log Z$, $\beta \log \int e^{\min(r, N)/\beta}\,d\nu > M$ for every large $N$.

The logarithm is natural.

Source: derived here, except that item 1 is the Donsker–Varadhan inequality, as in Varadhan, *Large
Deviations*, NYU lecture notes, 2010, Section 3, Lemma 1.2 (not read; unverified), and that items 1
and 2 are known on a finite set: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS
2023, Section 4, equation (4), with its derivation in Appendix A.1 of the supplementary material;
M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General
Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Appendix A.1
(not read; unverified). Background: P. Singhal, T. Goyal, J. Xu and G. Durrett, *A Long Way to Go:
Investigating Length Correlations in RLHF*, 2023 (not read; unverified). -/
theorem gibbs_value (ν : Measure α) [IsProbabilityMeasure ν] (r : α → ℝ) {β : ℝ}
    (hβ : 0 < β) :
    let V : Measure α → ℝ := fun μ ↦ ∫ x, r x ∂μ - β * (klDiv μ ν).toReal
    let Z : ℝ := ∫ x, exp (r x / β) ∂ν
    (Integrable (fun x ↦ exp (r x / β)) ν → ∀ μ : Measure α, IsProbabilityMeasure μ →
      klDiv μ ν ≠ ⊤ → Integrable r μ → V μ ≤ β * log Z) ∧
    (Integrable (fun x ↦ exp (r x / β)) ν → Integrable r (ν.tilted fun x ↦ r x / β) →
      klDiv (ν.tilted fun x ↦ r x / β) ν ≠ ⊤ ∧ V (ν.tilted fun x ↦ r x / β) = β * log Z ∧
      ∀ μ : Measure α, IsProbabilityMeasure μ → klDiv μ ν ≠ ⊤ → Integrable r μ →
        (V μ = β * log Z ↔ μ = ν.tilted fun x ↦ r x / β)) ∧
    (Measurable r → Integrable r ν → ∀ N : ℝ,
      klDiv (ν.tilted fun x ↦ min (r x) N / β) ν ≠ ⊤ ∧
      Integrable r (ν.tilted fun x ↦ min (r x) N / β) ∧
      β * log (∫ x, exp (min (r x) N / β) ∂ν) ≤ V (ν.tilted fun x ↦ min (r x) N / β)) ∧
    (Measurable r → ∀ M : ℝ, (¬ Integrable (fun x ↦ exp (r x / β)) ν ∨ M < β * log Z) →
      ∀ᶠ N : ℝ in atTop, M < β * log (∫ x, exp (min (r x) N / β) ∂ν)) := by
  intro V Z
  -- The value of a law in terms of the exponent `f = r / β`.
  have hV : ∀ μ : Measure α, V μ = β * (∫ x, r x / β ∂μ - (klDiv μ ν).toReal) := by
    intro μ
    simp only [V, integral_div]
    field_simp
  refine ⟨fun hZ μ hμ hKL hr ↦ ?_, fun hZ hrτ ↦ ?_, fun hrm hrν N ↦ ?_, fun hrm M hM ↦ ?_⟩
  · -- The Donsker–Varadhan inequality.
    obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hKL
    have h :=
      MathlibExt.InformationTheory.DonskerVaradhan.integral_sub_log_integral_exp_le_integral_llr
        hac hint (hr.div_const β) hZ
    rw [← toReal_klDiv_of_measure_eq hac (by simp)] at h
    rw [hV]
    nlinarith
  · have hfτ : Integrable (fun x ↦ r x / β) (ν.tilted fun x ↦ r x / β) := hrτ.div_const β
    obtain ⟨hKL, hKLeq⟩ := klDiv_tilted_left hZ hfτ
    refine ⟨hKL, ?_, fun μ hμ hKLμ hrμ ↦ ?_⟩
    · rw [hV, hKLeq]
      ring
    · obtain ⟨hKL', hKL'eq⟩ := klDiv_tilted_right hKLμ (hrμ.div_const β) hZ
      have hτ : IsProbabilityMeasure (ν.tilted fun x ↦ r x / β) := isProbabilityMeasure_tilted hZ
      rw [hV]
      constructor
      · intro h
        have h0 : (klDiv μ (ν.tilted fun x ↦ r x / β)).toReal = 0 := by
          have : ∫ x, r x / β ∂μ - (klDiv μ ν).toReal = log Z := by
            have := mul_left_cancel₀ hβ.ne' h
            exact this
          rw [hKL'eq]
          linarith
        rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h0 | h0
        · exact klDiv_eq_zero_iff.1 h0
        · exact absurd h0 hKL'
      · rintro rfl
        rw [hKLeq]
        ring
  · -- The truncated exponent is `ν`-integrable and bounded above.
    set g : α → ℝ := fun x ↦ min (r x) N / β with hg
    have hgm : Measurable g := (hrm.min measurable_const).div_const β
    have hgN : ∀ x, ‖exp (g x)‖ ≤ exp (N / β) := fun x ↦ by
      rw [norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 (div_le_div_of_nonneg_right (min_le_right _ _) hβ.le)
    have hexp : Integrable (fun x ↦ exp (g x)) ν :=
      Integrable.of_bound (hgm.exp).aestronglyMeasurable (exp (N / β))
        (Filter.Eventually.of_forall hgN)
    have hτ : IsProbabilityMeasure (ν.tilted g) := isProbabilityMeasure_tilted hexp
    -- The density of the tilt is bounded, so `ν`-integrable functions are integrable under it.
    have htr : ∀ f : α → ℝ, Integrable f ν → Integrable f (ν.tilted g) := fun f hf ↦ by
      rw [integrable_tilted_iff hexp]
      exact hf.bdd_mul (c := exp (N / β)) (hgm.exp).aestronglyMeasurable
        (Filter.Eventually.of_forall hgN)
    have hgτ : Integrable g (ν.tilted g) :=
      htr g ((hrν.inf (integrable_const N)).div_const β)
    have hrτ : Integrable r (ν.tilted g) := htr r hrν
    obtain ⟨hKL, hKLeq⟩ := klDiv_tilted_left hexp hgτ
    refine ⟨hKL, hrτ, ?_⟩
    simp only [V]
    rw [hKLeq]
    -- `r ≥ β g` pointwise.
    have hdiff : 0 ≤ ∫ x, (r x - β * g x) ∂(ν.tilted g) := by
      refine integral_nonneg fun x ↦ ?_
      change (0 : ℝ) ≤ r x - β * (min (r x) N / β)
      rw [mul_div_cancel₀ _ hβ.ne']
      linarith [min_le_left (r x) N]
    rw [integral_sub hrτ (hgτ.const_mul β), integral_const_mul] at hdiff
    nlinarith
  · -- Monotone convergence of the truncated normalizers.
    set F : ℕ → α → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (exp (min (r x) n / β)) with hF
    have hmono : ∀ x, Monotone fun n ↦ F n x := by
      intro x n m hnm
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hβ.le))
      exact min_le_min le_rfl (by exact_mod_cast hnm)
    have hlim : ∀ x, Tendsto (fun n ↦ F n x) atTop
        (𝓝 (ENNReal.ofReal (exp (r x / β)))) := by
      intro x
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈r x⌉₊) fun n hn ↦ ?_
      have : r x ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      simp only [hF, min_eq_left this]
    have hconv := lintegral_tendsto_of_tendsto_of_monotone (μ := ν)
      (fun n ↦ (((hrm.min measurable_const).div_const β).exp.ennreal_ofReal).aemeasurable)
      (Filter.Eventually.of_forall hmono) (Filter.Eventually.of_forall hlim)
    -- The target `e^{M/β}` is below the limit.
    have hbelow : ENNReal.ofReal (exp (M / β)) < ∫⁻ x, ENNReal.ofReal (exp (r x / β)) ∂ν := by
      by_cases hZi : Integrable (fun x ↦ exp (r x / β)) ν
      · have hM' : M < β * log Z := hM.resolve_left (not_not.2 hZi)
        rw [← ofReal_integral_eq_lintegral_ofReal hZi
          (Filter.Eventually.of_forall fun x ↦ (exp_pos _).le)]
        refine (ENNReal.ofReal_lt_ofReal_iff (integral_exp_pos hZi)).2 ?_
        have h1 : M / β < log Z := by
          rw [div_lt_iff₀ hβ]
          linarith
        have h2 := exp_lt_exp.2 h1
        rwa [exp_log (integral_exp_pos hZi)] at h2
      · have : ∫⁻ x, ENNReal.ofReal (exp (r x / β)) ∂ν = ⊤ := by
          by_contra hne
          refine hZi ⟨((hrm.div_const β).exp).aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ (exp_pos _).le)]
          exact lt_top_iff_ne_top.2 hne
        rw [this]
        exact ENNReal.ofReal_lt_top
    -- The truncated normalizers are integrals of bounded functions.
    have hintN : ∀ K : ℝ, Integrable (fun x ↦ exp (min (r x) K / β)) ν := by
      intro K
      refine Integrable.of_bound ((hrm.min measurable_const).div_const β).exp.aestronglyMeasurable
        (exp (K / β)) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 (div_le_div_of_nonneg_right (min_le_right _ _) hβ.le)
    obtain ⟨n₀, hn₀⟩ := (hconv.eventually (lt_mem_nhds hbelow)).exists
    filter_upwards [eventually_ge_atTop (n₀ : ℝ)] with N hN
    rw [← ofReal_integral_eq_lintegral_ofReal (hintN n₀)
      (Filter.Eventually.of_forall fun x ↦ (exp_pos _).le)] at hn₀
    have h1 := (ENNReal.ofReal_lt_ofReal_iff (integral_exp_pos (hintN n₀))).1 hn₀
    have h2 : ∫ x, exp (min (r x) n₀ / β) ∂ν ≤ ∫ x, exp (min (r x) N / β) ∂ν :=
      integral_mono (hintN n₀) (hintN N) fun x ↦
        exp_le_exp.2 (div_le_div_of_nonneg_right (min_le_min le_rfl hN) hβ.le)
    have h3 : M / β < log (∫ x, exp (min (r x) N / β) ∂ν) :=
      (lt_log_iff_exp_lt (integral_exp_pos (hintN N))).2 (h1.trans_le h2)
    rw [div_lt_iff₀ hβ] at h3
    linarith

-- `e^{b n / β} = (e^{b/β})^n`.
private theorem exp_mul_div (b β : ℝ) (n : ℕ) : exp (b * n / β) = exp (b / β) ^ n := by
  rw [← exp_nat_mul]
  ring_nf

-- Under a geometric law the number of tokens is integrable.
private theorem integrable_natCast_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (geometricMeasure p) := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
  rw [integrable_geometricMeasure_iff hp]
  have hr : ‖(1 - p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith [p.2.2]
  have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_right (p : ℝ)
  refine h.congr fun n ↦ ?_
  simp only [pow_one, Real.norm_eq_abs, Nat.abs_cast]
  ring

-- The mean of a geometric law: `(1 - p) / p`.
private theorem integral_natCast_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    ∫ n, (n : ℝ) ∂geometricMeasure p = (1 - p) / p := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
  rw [integral_geometricMeasure hp]
  have h := tsum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 - p)
    (by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith [p.2.2])
  have : (fun n : ℕ ↦ ((1 - p : ℝ) ^ n * p) • (n : ℝ)) =
      fun n : ℕ ↦ (p : ℝ) * ((n : ℝ) * (1 - p) ^ n) := by
    funext n; simp only [smul_eq_mul]; ring
  rw [this, tsum_mul_left, h, show (1 : ℝ) - (1 - p) = p by ring]
  field_simp

-- The normalizer of the tilt by `b n / β` of a geometric law, when `q = (1 - p) e^{b/β} < 1`.
private theorem integral_exp_geometricMeasure {p : unitInterval} (hp : p ≠ 0) {b β : ℝ}
    (hq : (1 - p) * exp (b / β) < 1) :
    Integrable (fun n : ℕ ↦ exp (b * n / β)) (geometricMeasure p) ∧
      ∫ n, exp (b * n / β) ∂geometricMeasure p = p / (1 - (1 - p) * exp (b / β)) := by
  have hq0 : 0 ≤ (1 - p) * exp (b / β) := mul_nonneg (by linarith [p.2.2]) (exp_pos _).le
  have hterm : ∀ n : ℕ, (1 - p : ℝ) ^ n * p * exp (b * n / β) =
      p * ((1 - p) * exp (b / β)) ^ n := by
    intro n; rw [exp_mul_div, mul_pow]; ring
  refine ⟨?_, ?_⟩
  · rw [integrable_geometricMeasure_iff hp]
    refine ((summable_geometric_of_lt_one hq0 hq).mul_left (p : ℝ)).congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), hterm]
  · rw [integral_geometricMeasure hp]
    simp only [smul_eq_mul, hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq, div_eq_mul_inv]
    rfl

-- When `q = (1 - p) e^{b/β} ≥ 1`, the normalizer is infinite.
private theorem not_integrable_exp_geometricMeasure {p : unitInterval} (hp : p ≠ 0) {b β : ℝ}
    (hq : 1 ≤ (1 - p) * exp (b / β)) :
    ¬ Integrable (fun n : ℕ ↦ exp (b * n / β)) (geometricMeasure p) := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
  rw [integrable_geometricMeasure_iff hp]
  intro h
  have h' : Summable fun n : ℕ ↦ ((1 - p) * exp (b / β)) ^ n := by
    refine (h.mul_left (p : ℝ)⁻¹).congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_mul_div, mul_pow]
    field_simp
  have := summable_geometric_iff_norm_lt_one.1 h'
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at this
  linarith

-- The tilt of a geometric law by `b n / β` is the geometric law of ratio `(1 - p) e^{b/β}`.
private theorem tilted_geometricMeasure {p p' : unitInterval} (hp : p ≠ 0) (hp' : p' ≠ 0) {b β : ℝ}
    (hq : (1 - p' : ℝ) = (1 - p) * exp (b / β)) :
    (geometricMeasure p).tilted (fun n : ℕ ↦ b * n / β) = geometricMeasure p' := by
  have hp'0 : (0 : ℝ) < p' := lt_of_le_of_ne p'.2.1 (fun h ↦ hp' (Subtype.ext h.symm))
  have hq1 : (1 - p) * exp (b / β) < 1 := by rw [← hq]; linarith
  obtain ⟨-, hZ⟩ := integral_exp_geometricMeasure hp hq1
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [tilted_apply' _ _ (measurableSet_singleton n), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, geometricMeasure_singleton hp,
    geometricMeasure_singleton hp', hZ, ← hq, smul_eq_mul,
    ← ENNReal.ofReal_mul (geometricMeasure_nonneg p n)]
  · congr 1
    rw [exp_mul_div]
    have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
    have : (1 - p : ℝ) ^ n * exp (b / β) ^ n = (1 - p') ^ n := by rw [← mul_pow, hq]
    field_simp
    linear_combination (p' : ℝ) * this

/-- **With a bonus $b$ per token, a KL penalty $\beta > 0$ and a reference that ends the answer
with probability $p > 0$ at each step, the best law of the number of tokens is geometric with ratio
$(1 - p)e^{b/\beta}$ when this is below $1$, and otherwise the objective is unbounded and no law is
best.** Let $n \in \mathbb N$ be the number of tokens before the end of an answer, $0 < p \le 1$,
$b$ a real number and $\beta > 0$. The reference law of $n$ is geometric, with masses
$(1 - p)^n p$. For a probability law $\mu$ of $n$ let
$V(\mu) = b\, \mathbb E_\mu n - \beta\, \mathrm{KL}(\mu \,\|\, \mathrm{ref})$, the Kullback–Leibler
divergence taken as a real number, and let $q = (1 - p)e^{b/\beta}$. The laws considered have a
finite mean and a finite divergence from the reference.

1. If $q < 1$, let $p' = 1 - q$. The geometric law with masses $(1 - p')^n p'$ has mean
   $(1 - p')/p'$, finite divergence and value $\beta \log(p/p')$, and every law $\mu$ considered has
   $V(\mu) \le \beta \log(p/p')$, with equality only for this geometric law.
2. If $q \ge 1$, then for every real $M$ some law considered has a value above $M$.

The logarithm is natural.

Source: derived here. Background: P. Singhal, T. Goyal, J. Xu and G. Durrett, *A Long Way to Go:
Investigating Length Correlations in RLHF*, 2023 (not read; unverified). -/
theorem geometric_length_bonus {p : unitInterval} (hp : p ≠ 0) (b : ℝ) {β : ℝ} (hβ : 0 < β) :
    let V : Measure ℕ → ℝ := fun μ ↦
      b * ∫ n, (n : ℝ) ∂μ - β * (klDiv μ (geometricMeasure p)).toReal
    (∀ p' : unitInterval, p' ≠ 0 → (1 - p' : ℝ) = (1 - p) * exp (b / β) →
      ∫ n, (n : ℝ) ∂geometricMeasure p' = (1 - p') / p' ∧
      klDiv (geometricMeasure p') (geometricMeasure p) ≠ ⊤ ∧
      V (geometricMeasure p') = β * log (p / p') ∧
      ∀ μ : Measure ℕ, IsProbabilityMeasure μ → klDiv μ (geometricMeasure p) ≠ ⊤ →
        Integrable (fun n : ℕ ↦ (n : ℝ)) μ →
        V μ ≤ V (geometricMeasure p') ∧ (V μ = V (geometricMeasure p') ↔ μ = geometricMeasure p')) ∧
    (1 ≤ (1 - p) * exp (b / β) → ∀ M : ℝ, ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      klDiv μ (geometricMeasure p) ≠ ⊤ ∧ Integrable (fun n : ℕ ↦ (n : ℝ)) μ ∧ M < V μ) := by
  intro V
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
  have hV : ∀ μ : Measure ℕ,
      V μ = ∫ n, b * (n : ℝ) ∂μ - β * (klDiv μ (geometricMeasure p)).toReal := by
    intro μ
    simp only [V, integral_const_mul]
  have hrm : Measurable fun n : ℕ ↦ b * (n : ℝ) := measurable_of_countable _
  have H := gibbs_value (geometricMeasure p) (fun n : ℕ ↦ b * (n : ℝ)) hβ
  dsimp only at H
  obtain ⟨H1, H2, H3, H4⟩ := H
  refine ⟨fun p' hp' hq ↦ ?_, fun hq M ↦ ?_⟩
  · have hp'0 : (0 : ℝ) < p' := lt_of_le_of_ne p'.2.1 (fun h ↦ hp' (Subtype.ext h.symm))
    have hq1 : (1 - p) * exp (b / β) < 1 := by rw [← hq]; linarith
    obtain ⟨hint, hZ⟩ := integral_exp_geometricMeasure hp hq1
    have htilt := tilted_geometricMeasure hp hp' hq
    have hZ' : ∫ n, exp (b * (n : ℝ) / β) ∂geometricMeasure p = p / p' := by
      rw [hZ, ← hq]; ring_nf
    have hrτ : Integrable (fun n : ℕ ↦ b * (n : ℝ)) (geometricMeasure p') :=
      (integrable_natCast_geometricMeasure hp').const_mul b
    obtain ⟨hKL, hval, huniq⟩ := H2 hint (htilt ▸ hrτ)
    rw [htilt, hZ'] at hval
    rw [htilt] at hKL huniq
    refine ⟨integral_natCast_geometricMeasure hp', hKL, by rw [hV, hval], fun μ hμ hKLμ hnμ ↦ ?_⟩
    have hrμ : Integrable (fun n : ℕ ↦ b * (n : ℝ)) μ := hnμ.const_mul b
    have hle := H1 hint μ hμ hKLμ hrμ
    rw [hZ'] at hle
    refine ⟨?_, ?_⟩
    · rw [hV, hV, hval]
      exact hle
    · rw [hV, hV, hval, ← hZ']
      have := huniq μ hμ hKLμ hrμ
      rw [hZ'] at this ⊢
      exact this
  · -- Here `b > 0` and the normalizer is infinite.
    have hb : 0 < b := by
      by_contra hb
      push Not at hb
      have : exp (b / β) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hb hβ.le)
      have := mul_le_mul_of_nonneg_left this (by linarith [p.2.2] : (0 : ℝ) ≤ 1 - p)
      linarith
    have hnot := not_integrable_exp_geometricMeasure hp hq
    have hrν : Integrable (fun n : ℕ ↦ b * (n : ℝ)) (geometricMeasure p) :=
      (integrable_natCast_geometricMeasure hp).const_mul b
    obtain ⟨N, hMN⟩ := (H4 hrm M (Or.inl hnot)).exists
    obtain ⟨hKL, hrτ, hval⟩ := H3 hrm hrν N
    have hexp : Integrable (fun n : ℕ ↦ exp (min (b * (n : ℝ)) N / β)) (geometricMeasure p) := by
      refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (exp (N / β))
        (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 (div_le_div_of_nonneg_right (min_le_right _ _) hβ.le)
    refine ⟨_, isProbabilityMeasure_tilted hexp, hKL, ?_, ?_⟩
    · refine (hrτ.div_const b).congr (Filter.Eventually.of_forall fun n ↦ ?_)
      field_simp
    · rw [hV]
      linarith

/-- **For $b > 0$ and $0 < p < 1$ the ratio $(1 - p)e^{b/\beta}$ is below $1$ exactly when
$\beta > b/\log(1/(1 - p))$, and the mean length of the best law tends to infinity as $\beta$
decreases to this threshold.** Let $b > 0$, $0 < p < 1$, $\beta_0 = b/\log(1/(1 - p))$, and for
$\beta > 0$ let $q(\beta) = (1 - p)e^{b/\beta}$. Then:

1. $q(\beta_0) = 1$;
2. for every $\beta > 0$, $q(\beta) < 1$ if and only if $\beta > \beta_0$;
3. $q(\beta)/(1 - q(\beta))$, the mean of the geometric law with ratio $q(\beta)$, tends to
   infinity as $\beta$ decreases to $\beta_0$.

The logarithm is natural.

Source: derived here. Background: P. Singhal, T. Goyal, J. Xu and G. Durrett, *A Long Way to Go:
Investigating Length Correlations in RLHF*, 2023 (not read; unverified). -/
theorem tendsto_mean_length {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℝ} (hb : 0 < b) :
    ((1 - p) * exp (b / (b / log (1 / (1 - p)))) = 1) ∧
    (∀ β, 0 < β → ((1 - p) * exp (b / β) < 1 ↔ b / log (1 / (1 - p)) < β)) ∧
    Tendsto (fun β ↦ (1 - p) * exp (b / β) / (1 - (1 - p) * exp (b / β)))
      (𝓝[>] (b / log (1 / (1 - p)))) atTop := by
  set L := log (1 / (1 - p)) with hL
  have hL0 : 0 < L := log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hβ₀ : 0 < b / L := div_pos hb hL0
  have hexpL : exp L = 1 / (1 - p) := exp_log (by positivity)
  have item1 : (1 - p) * exp (b / (b / L)) = 1 := by
    rw [div_div_cancel₀ hb.ne', hexpL]
    field_simp
  have item2 : ∀ β, 0 < β → ((1 - p) * exp (b / β) < 1 ↔ b / L < β) := by
    intro β hβ
    have h1p : 0 < 1 - p := by linarith
    have key : (1 - p) * exp (b / β) < 1 ↔ exp (b / β) < exp L := by
      rw [hexpL, lt_div_iff₀ h1p, mul_comm]
    rw [key, exp_lt_exp, div_lt_iff₀ hβ, div_lt_iff₀ hL0, mul_comm]
  refine ⟨item1, item2, ?_⟩
  -- The ratio tends to `1` from below.
  have hcont : ContinuousAt (fun β ↦ (1 - p) * exp (b / β)) (b / L) :=
    (continuousAt_const.div continuousAt_id hβ₀.ne').rexp.const_mul _
  have hq : Tendsto (fun β ↦ (1 - p) * exp (b / β)) (𝓝[>] (b / L)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (b / L)))
      rwa [item1] at this
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact (item2 β (hβ₀.trans hβ)).2 hβ
  -- `x / (1 - x)` tends to infinity as `x` increases to `1`.
  have hg : Tendsto (fun x : ℝ ↦ x / (1 - x)) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 hx
    have h2 : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
      continuous_id.continuousAt
    exact (h2.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h1)).congr fun x ↦ by
      simp [div_eq_mul_inv]
  exact hg.comp hq

end MathlibExt.InformationTheory.LengthBonus
