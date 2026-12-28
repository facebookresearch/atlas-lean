/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmallestDenominatorLimitLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# The log moments of smallest denominators

Statements from Jens Marklof, *The Log Moments of Smallest Denominators*,
INTEGERS 24 (2024), Article A55 (arXiv:2312.15303).

`q_min(x, δ)` is the smallest denominator of a rational number in the open
interval of length `δ` centred at `x`. The limit law of
`log q_min(x, δ) + ½ log δ` for uniformly random `x` has the explicit density
`η_log` of the paper's Equation (1.3).

For `0 ≤ a ≤ b ≤ 1`, the integral over `[a, b]` of the `n`-th power of
`log q_min(x, δ) + ½ log δ` converges, as `δ → 0⁺`, to `b - a` times the
`n`-th moment of `η_log`.
-/

open Filter Topology MeasureTheory Set

namespace MetaMathlibExt

@[expose] public section

/-- **Upper bounds on the smallest denominator.** Let $x$ be a real number, let $\delta > 0$ be
real, let $q$ be a natural number and let $q_{\min}(x, \delta)$ be the smallest denominator. Then
$q_{\min}(x, \delta) \le q$ if and only if there are a positive integer $q' \le q$ and an integer
$p$ with $|x - p/q'| < \delta/2$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Equation (1.1). -/
theorem smallestDenominator_le_iff (x : ℝ) {δ : ℝ} (hδ : 0 < δ) (q : ℕ) :
    smallestDenominator x δ ≤ q ↔ ∃ q' ≤ q, 0 < q' ∧ ∃ p : ℤ, |x - p / q'| < δ / 2 := by
  constructor
  · intro h
    exact ⟨_, h, smallestDenominator_spec x hδ⟩
  · rintro ⟨q', hq', hq0, p, hp⟩
    exact (smallestDenominator_le hq0 hp).trans hq'

/-! ### Moments of measures with exponential tails -/

/-- The ray beyond `t`, away from `0`: `(-∞, t]` for `t < 0` and `(t, ∞)` for `t ≥ 0`. -/
private noncomputable def outerRay (t : ℝ) : Set ℝ := if t < 0 then Iic t else Ioi t

private theorem measurableSet_outerRay (t : ℝ) : MeasurableSet (outerRay t) := by
  unfold outerRay
  split_ifs
  exacts [measurableSet_Iic, measurableSet_Ioi]

/-- The derivative of `t ^ (n + 1)`, with its sign changed for `t < 0`. -/
private noncomputable def momentWeight (n : ℕ) (t : ℝ) : ℝ :=
  if t < 0 then -((n + 1) * t ^ n) else (n + 1) * t ^ n

private theorem integrable_exp_neg_abs : Integrable fun t : ℝ => Real.exp (-|t|) :=
  .of_integral_ne_zero <| by
    rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero]
    norm_num

private theorem norm_momentWeight_mul_le (n : ℕ) {t y C : ℝ} (h0 : 0 ≤ y)
    (hy : y ≤ C * Real.exp (-2 * |t|)) :
    ‖momentWeight n t‖ * y ≤ C * (n + 1).factorial * Real.exp (-|t|) := by
  have hw : ‖momentWeight n t‖ = (n + 1) * |t| ^ n := by
    unfold momentWeight
    split_ifs <;> simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
  have h := (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (abs_nonneg t) n)
  calc ‖momentWeight n t‖ * y
      ≤ (n + 1) * (Real.exp |t| * n.factorial) * (C * Real.exp (-2 * |t|)) := by
        rw [hw]
        gcongr
    _ = C * (n + 1).factorial * (Real.exp |t| * Real.exp (-2 * |t|)) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
    _ = C * (n + 1).factorial * Real.exp (-|t|) := by
        rw [← Real.exp_add]
        ring_nf

/-- The integral of `momentWeight n` over the points `t` whose outer ray contains `s`. -/
private theorem integral_momentWeight_mul_indicator (n : ℕ) (s : ℝ) :
    ∫ t, momentWeight n t * (outerRay t).indicator 1 s = s ^ (n + 1) := by
  have h0 : ∫ t in (0 : ℝ)..s, (n + 1) * t ^ n = s ^ (n + 1) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    field_simp
    simp
  rw [← h0]
  rcases le_total 0 s with h | h
  · rw [intervalIntegral.integral_of_le h, ← integral_Ico_eq_integral_Ioc,
      ← integral_indicator measurableSet_Ico]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : t < 0
    · simp [outerRay, indicator, ht, ht.trans_le h, ht.not_ge]
    · simp [momentWeight, outerRay, indicator, ht, not_lt.mp ht]
  · rw [intervalIntegral.integral_of_ge h, ← integral_Ico_eq_integral_Ioc,
      ← integral_indicator measurableSet_Ico, ← integral_neg]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : t < 0
    · simp [momentWeight, outerRay, indicator, ht, neg_ite]
    · simp [outerRay, indicator, ht, h.trans (not_lt.mp ht)]

/-- If the outer rays of a finite measure on `ℝ` have exponentially small mass, its moment of order
`n + 1` is the integral of these masses against `momentWeight n`. -/
private theorem integral_pow_eq_integral_outerRay {m : Measure ℝ} [IsFiniteMeasure m] {C : ℝ}
    (hm : ∀ t, m.real (outerRay t) ≤ C * Real.exp (-2 * |t|)) (n : ℕ) :
    Integrable (fun t => momentWeight n t * m.real (outerRay t)) ∧
      ∫ s, s ^ (n + 1) ∂m = ∫ t, momentWeight n t * m.real (outerRay t) := by
  let k (t s : ℝ) : ℝ := momentWeight n t * (outerRay t).indicator 1 s
  have hk (t : ℝ) : ∫ s, k t s ∂m = momentWeight n t * m.real (outerRay t) := by
    rw [integral_const_mul, integral_indicator_one (measurableSet_outerRay t)]
  have hk' (t : ℝ) : ∫ s, ‖k t s‖ ∂m = ‖momentWeight n t‖ * m.real (outerRay t) := by
    have (s : ℝ) : ‖k t s‖ = ‖momentWeight n t‖ * (outerRay t).indicator 1 s := by
      rw [norm_mul, norm_indicator_eq_indicator_norm]
      simp [indicator]
    simp_rw [this, integral_const_mul, integral_indicator_one (measurableSet_outerRay t)]
  have hmeas : Measurable (Function.uncurry k) := by
    refine .mul (f := fun p : ℝ × ℝ => momentWeight n p.1)
      (g := {p : ℝ × ℝ | p.2 ∈ outerRay p.1}.indicator 1) ?_ (measurable_one.indicator ?_)
    · unfold momentWeight
      exact .ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
    · have : {p : ℝ × ℝ | p.2 ∈ outerRay p.1} =
          {p | p.1 < 0 ∧ p.2 ≤ p.1 ∨ ¬p.1 < 0 ∧ p.1 < p.2} := by
        ext p
        by_cases h : p.1 < 0
        · simp [outerRay, h]
        · simp [outerRay, h, not_lt.mp h]
      rw [this, measurableSet_setOfPred]
      fun_prop
  have hint : Integrable (Function.uncurry k) (volume.prod m) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨.of_forall fun t =>
      ((integrable_const (1 : ℝ)).indicator (measurableSet_outerRay t)).const_mul
        (momentWeight n t), ?_⟩
    refine (integrable_exp_neg_abs.const_mul (C * (n + 1).factorial)).mono'
      hmeas.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun t => ?_)
    simp only [Function.uncurry_apply_pair, hk']
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_momentWeight_mul_le n measureReal_nonneg (hm t)
  refine ⟨by simpa only [Function.uncurry_apply_pair, hk] using hint.integral_prod_left, ?_⟩
  calc ∫ s, s ^ (n + 1) ∂m = ∫ s, (∫ t, k t s) ∂m := by
        simp_rw [k, integral_momentWeight_mul_indicator n]
    _ = ∫ t, ∫ s, k t s ∂m := (integral_integral_swap hint).symm
    _ = _ := by simp_rw [hk]

/-- Let `μ i` and `ν` be finite measures on `ℝ`, and `l` a countably generated nontrivial filter.
Suppose that, for each real `t`, the mass of `outerRay t` under `μ i` converges along `l` to its
mass under `ν`, and that, eventually along `l`, it is at most `C * exp (-2 * |t|)` for every real
`t`. Then the moments of `μ i` of each positive integer order converge along `l` to those of `ν`. -/
private theorem tendsto_integral_pow_of_outerRay {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)] {ν : Measure ℝ}
    [IsFiniteMeasure ν] {C : ℝ}
    (hμ : ∀ᶠ i in l, ∀ t, (μ i).real (outerRay t) ≤ C * Real.exp (-2 * |t|))
    (hlim : ∀ t, Tendsto (fun i => (μ i).real (outerRay t)) l (𝓝 (ν.real (outerRay t))))
    (n : ℕ) :
    Tendsto (fun i => ∫ s, s ^ (n + 1) ∂μ i) l (𝓝 (∫ s, s ^ (n + 1) ∂ν)) := by
  have hν (t : ℝ) : ν.real (outerRay t) ≤ C * Real.exp (-2 * |t|) :=
    le_of_tendsto (hlim t) (hμ.mono fun i hi => hi t)
  rw [(integral_pow_eq_integral_outerRay hν n).2]
  refine Tendsto.congr' (hμ.mono fun i hi => (integral_pow_eq_integral_outerRay hi n).2.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => C * (n + 1).factorial * Real.exp (-|t|))
    (hμ.mono fun i hi => (integral_pow_eq_integral_outerRay hi n).1.aestronglyMeasurable)
    (hμ.mono fun i hi => .of_forall fun t => ?_) (integrable_exp_neg_abs.const_mul _)
    (.of_forall fun t => (hlim t).const_mul _)
  rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
  exact norm_momentWeight_mul_le n measureReal_nonneg (hi t)

/-! ### Tails of the smallest denominator -/

/-- If each point of `S ⊆ [0, 1]` is within `r k` of a fraction of denominator `k` for some
`1 ≤ k ≤ M`, and `0 ≤ r k` and `2 (k + 1) r k ≤ B` for every `1 ≤ k ≤ M`, then `S` has measure at
most `M B`. -/
private theorem volume_real_le_of_near_fractions {S : Set ℝ} {M : ℕ} {r : ℕ → ℝ} {B : ℝ}
    (hr : ∀ k ∈ Finset.Icc 1 M, 0 ≤ r k ∧ (k + 1) * (2 * r k) ≤ B)
    (hS : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1 ∧ ∃ k ∈ Finset.Icc 1 M, ∃ p : ℤ, |x - p / k| ≤ r k) :
    volume.real S ≤ M * B := by
  have hsub : S ⊆ ⋃ k ∈ Finset.Icc 1 M, ⋃ p ∈ Finset.range (k + 1),
      Metric.closedBall ((p : ℝ) / k) (r k) := by
    intro x hx
    obtain ⟨⟨hx0, hx1⟩, k, hk, p, hp⟩ := hS x hx
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    simp only [mem_iUnion, Metric.mem_closedBall, Real.dist_eq, Finset.mem_range]
    refine ⟨k, hk, ?_⟩
    rw [abs_le] at hp
    rcases lt_or_ge p 0 with h | h
    · have : (p : ℝ) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h.le) hk0.le
      exact ⟨0, by omega, by rw [Nat.cast_zero, zero_div, abs_le]; constructor <;> linarith⟩
    rcases le_or_gt p k with h' | h'
    · lift p to ℕ using h
      exact ⟨p, by omega, abs_le.mpr (by simpa using hp)⟩
    · have : (1 : ℝ) ≤ p / k := (one_le_div hk0).mpr (by exact_mod_cast h'.le)
      exact ⟨k, by omega, by rw [div_self hk0.ne', abs_le]; constructor <;> linarith⟩
  have hfin : volume (⋃ k ∈ Finset.Icc 1 M, ⋃ p ∈ Finset.range (k + 1),
      Metric.closedBall ((p : ℝ) / k) (r k)) ≠ ⊤ :=
    (measure_biUnion_lt_top (Finset.finite_toSet _) fun k _ =>
      measure_biUnion_lt_top (Finset.finite_toSet _) fun p _ => measure_closedBall_lt_top).ne
  calc volume.real S ≤ _ := measureReal_mono hsub hfin
    _ ≤ ∑ k ∈ Finset.Icc 1 M, volume.real (⋃ p ∈ Finset.range (k + 1),
        Metric.closedBall ((p : ℝ) / k) (r k)) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 M, B := by
        refine Finset.sum_le_sum fun k hk => (measureReal_biUnion_finset_le _ _).trans ?_
        simpa [Real.volume_real_closedBall (hr k hk).1] using (hr k hk).2
    _ = M * B := by simp

/-- For `0 < δ`, the points of `[0, 1]` whose smallest denominator exceeds `N ≥ 1` have measure at
most `8 / (δ (N + 1) ^ 2)`. -/
private theorem volume_real_lt_smallestDenominator_le {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 0 < N) :
    volume.real {x ∈ Icc (0 : ℝ) 1 | N < smallestDenominator x δ} ≤ 8 / (δ * (N + 1) ^ 2) := by
  have hN' : (0 : ℝ) < N + 1 := by positivity
  refine (volume_real_le_of_near_fractions (M := ⌊2 / (δ * (N + 1))⌋₊)
    (r := fun k => 1 / (k * (N + 1))) (B := 4 / (N + 1)) (fun k hk => ?_) ?_).trans ?_
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    refine ⟨by positivity, ?_⟩
    rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hN']
    nlinarith
  · rintro x ⟨hx, hlt⟩
    obtain ⟨k, hk, hkN, h⟩ := Real.exists_nat_abs_mul_sub_round_le x hN
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hd : |x - round (k * x) / k| ≤ 1 / (k * (N + 1)) := by
      rw [show x - round (k * x) / k = (k * x - round (k * x)) / k by field_simp, abs_div,
        abs_of_pos hk0, div_le_iff₀ hk0]
      exact h.trans_eq (by field_simp)
    have hfar := (not_lt.mp (not_mem_window_of_lt_smallestDenominator hk
      (hkN.trans_lt hlt) (round (k * x)))).trans hd
    refine ⟨hx, k, Finset.mem_Icc.mpr ⟨hk, Nat.le_floor ?_⟩, _, hd⟩
    rw [div_le_div_iff₀ two_pos (by positivity)] at hfar
    rw [le_div_iff₀ (by positivity)]
    linarith
  · calc (⌊2 / (δ * (N + 1))⌋₊ : ℝ) * (4 / (N + 1)) ≤ 2 / (δ * (N + 1)) * (4 / (N + 1)) := by
          gcongr
          exact Nat.floor_le (by positivity)
      _ = 8 / (δ * (N + 1) ^ 2) := by
          field_simp
          norm_num

/-- For `0 < δ`, the points of `[0, 1]` whose smallest denominator is at most `N` have measure at
most `2 δ N ^ 2`. -/
private theorem volume_real_smallestDenominator_le_le {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    volume.real {x ∈ Icc (0 : ℝ) 1 | smallestDenominator x δ ≤ N} ≤ 2 * (δ * N ^ 2) := by
  refine (volume_real_le_of_near_fractions (M := N) (r := fun _ => δ / 2) (B := 2 * δ * N)
    (fun k hk => ⟨by positivity, ?_⟩) ?_).trans_eq (by ring)
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    nlinarith
  · rintro x ⟨hx, hle⟩
    obtain ⟨h0, p, hp⟩ := smallestDenominator_spec x hδ
    exact ⟨hx, _, Finset.mem_Icc.mpr ⟨h0, hle⟩, p, hp.le⟩

private theorem measurable_smallestDenominator {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun x => smallestDenominator x δ :=
  measurable_of_Iic fun q => by
    have h : (fun x => smallestDenominator x δ) ⁻¹' Iic q =
        {x : ℝ | ∃ q' ≤ q, 0 < q' ∧ ∃ p : ℤ, |x - p / q'| < δ / 2} :=
      Set.ext fun x => smallestDenominator_le_iff x hδ q
    rw [h, measurableSet_setOfPred]
    fun_prop

/-! ### The normalised logarithm -/

/-- The normalised logarithm `log q_min(x, δ) + log δ / 2`. -/
private noncomputable def normalizedLog (δ x : ℝ) : ℝ :=
  Real.log (smallestDenominator x δ) + Real.log δ / 2

private theorem measurable_normalizedLog {δ : ℝ} (hδ : 0 < δ) : Measurable (normalizedLog δ) := by
  have h : Measurable fun x => (smallestDenominator x δ : ℝ) :=
    measurable_from_nat.comp (measurable_smallestDenominator hδ)
  exact h.log.add_const _

/-- The tails of the normalised logarithm on `[0, 1]` are exponentially small, uniformly in
`0 < δ ≤ 1`. -/
private theorem volume_real_normalizedLog_mem_outerRay_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    (t : ℝ) :
    volume.real {x ∈ Icc (0 : ℝ) 1 | normalizedLog δ x ∈ outerRay t} ≤
      8 * Real.exp (-2 * |t|) := by
  have hlt (x : ℝ) : t < normalizedLog δ x ↔ ⌊Real.exp t / √δ⌋₊ < smallestDenominator x δ := by
    rw [normalizedLog, ← sub_lt_iff_lt_add, log_smallestDenominator_gt_iff h0]
  have hle (x : ℝ) : normalizedLog δ x ≤ t ↔ smallestDenominator x δ ≤ ⌊Real.exp t / √δ⌋₊ := by
    rw [← not_lt, hlt, not_lt]
  have hsq : δ * (Real.exp t / √δ) ^ 2 = Real.exp (2 * t) := by
    rw [div_pow, Real.sq_sqrt h0.le, mul_div_cancel₀ _ h0.ne', ← Real.exp_nat_mul]
    norm_num
  by_cases ht : t < 0
  · simp only [outerRay, ht, ↓reduceIte, mem_Iic, hle]
    calc _ ≤ 2 * (δ * (⌊Real.exp t / √δ⌋₊ : ℝ) ^ 2) := volume_real_smallestDenominator_le_le h0 _
      _ ≤ 2 * (δ * (Real.exp t / √δ) ^ 2) := by
          gcongr
          exact Nat.floor_le (by positivity)
      _ ≤ 8 * Real.exp (-2 * |t|) := by
          rw [hsq, abs_of_neg ht, neg_mul_neg]
          linarith [Real.exp_pos (2 * t)]
  · have hN : 0 < ⌊Real.exp t / √δ⌋₊ := Nat.floor_pos.mpr <|
      (one_le_div (Real.sqrt_pos.mpr h0)).mpr <|
        (Real.sqrt_le_one.mpr h1).trans (Real.one_le_exp (not_lt.mp ht))
    simp only [outerRay, ht, ↓reduceIte, mem_Ioi, hlt]
    calc _ ≤ 8 / (δ * (⌊Real.exp t / √δ⌋₊ + 1 : ℝ) ^ 2) :=
          volume_real_lt_smallestDenominator_le h0 hN
      _ ≤ 8 / (δ * (Real.exp t / √δ) ^ 2) := by
          gcongr
          exact (Nat.lt_floor_add_one _).le
      _ = 8 * Real.exp (-2 * |t|) := by
          rw [hsq, abs_of_nonneg (not_lt.mp ht), neg_mul, Real.exp_neg, div_eq_mul_inv]

/-- **Convergence of the log moments of smallest denominators.** Let $0 \le a \le b \le 1$ be
real numbers and let $n \ge 0$ be an integer. For real $x$ and $\delta > 0$ let
$q_{\min}(x, \delta)$ be the smallest positive integer $q$ such that some rational $p/q$ lies in
the open interval $(x - \delta/2, x + \delta/2)$, and let $\eta_{\log}$ be the log smallest
denominator density. Then, as $\delta \to 0^+$,
$$
\int_a^b \bigl(\log q_{\min}(x, \delta) + \tfrac12 \log \delta\bigr)^n \, dx \to \mu_n \, (b - a),
$$
where $\mu_n = \int_{-\infty}^{\infty} s^n \, \eta_{\log}(s) \, ds$.

The moment $\mu_n$ is an integral over the whole real line: $\eta_{\log}$ has mass $3/\pi^2$ on
$(-\infty, 0]$, so integrating only over $s \ge 0$ would give $\mu_0 = 1 - 3/\pi^2$ instead of
the correct limit $1$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Proposition 2 (`integers-2024-A55-prop-2`). -/
public theorem tendsto_integral_log_smallestDenominator_pow (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (n : ℕ) :
    Tendsto (fun δ => ∫ x in Set.Icc a b,
        (Real.log (smallestDenominator x δ) + Real.log δ / 2) ^ n)
      (𝓝[>] 0) (𝓝 ((∫ s, s ^ n * logSmallestDenominatorDensity s) * (b - a))) := by
  have hc : 0 ≤ b - a := sub_nonneg.mpr hab
  rcases n with _ | n
  · simp [integral_logSmallestDenominatorDensity, hc]
  -- `μ δ` is the law of the normalised logarithm on `[a, b]`, and `ν` is its limit.
  let μ (δ : ℝ) : Measure ℝ := (volume.restrict (Icc a b)).map (normalizedLog δ)
  let ν : Measure ℝ :=
    volume.withDensity fun s => ENNReal.ofReal ((b - a) * logSmallestDenominatorDensity s)
  have hη : Integrable fun s => (b - a) * logSmallestDenominatorDensity s :=
    (Integrable.of_integral_ne_zero
      (integral_logSmallestDenominatorDensity.trans_ne one_ne_zero)).const_mul _
  have hη0 (s : ℝ) : 0 ≤ (b - a) * logSmallestDenominatorDensity s :=
    mul_nonneg hc (logSmallestDenominatorDensity_nonneg s)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hη.hasFiniteIntegral
  have hμ {δ : ℝ} (hδ : 0 < δ) {S : Set ℝ} (hS : MeasurableSet S) :
      (μ δ).real S = volume.real {x ∈ Icc a b | normalizedLog δ x ∈ S} := by
    rw [map_measureReal_apply (measurable_normalizedLog hδ) hS,
      measureReal_restrict_apply (measurable_normalizedLog hδ hS), inter_comm]
    rfl
  have hν {S : Set ℝ} (hS : MeasurableSet S) :
      ν.real S = (b - a) * ∫ s in S, logSmallestDenominatorDensity s := by
    rw [measureReal_def, withDensity_apply _ hS, ← integral_const_mul,
      integral_eq_lintegral_of_nonneg_ae (.of_forall hη0) hη.aestronglyMeasurable.restrict]
  have hIoi (t : ℝ) : Tendsto (fun δ => (μ δ).real (Ioi t)) (𝓝[>] 0) (𝓝 (ν.real (Ioi t))) := by
    rw [hν measurableSet_Ioi]
    refine (tendsto_volume_log_smallestDenominator_gt a b t ha hab hb).2.2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [hμ hδ measurableSet_Ioi, mem_Ioi, normalizedLog, ← sub_lt_iff_lt_add,
      measureReal_def]
  have huniv : Tendsto (fun δ => (μ δ).real univ) (𝓝[>] 0) (𝓝 (ν.real univ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [hμ hδ MeasurableSet.univ, hν MeasurableSet.univ, Measure.restrict_univ,
      integral_logSmallestDenominatorDensity, mul_one, mem_univ, sep_true,
      Real.volume_real_Icc_of_le hab]
  have hlim (t : ℝ) :
      Tendsto (fun δ => (μ δ).real (outerRay t)) (𝓝[>] 0) (𝓝 (ν.real (outerRay t))) := by
    unfold outerRay
    split_ifs
    · simp_rw [← compl_Ioi, measureReal_compl measurableSet_Ioi]
      exact huniv.sub (hIoi t)
    · exact hIoi t
  have htail : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t,
      (μ δ).real (outerRay t) ≤ 8 * Real.exp (-2 * |t|) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ t
    rw [hμ hδ.1 (measurableSet_outerRay t)]
    refine le_trans (measureReal_mono ?_ ?_)
      (volume_real_normalizedLog_mem_outerRay_le hδ.1 hδ.2.le t)
    · exact fun x hx => ⟨Icc_subset_Icc ha hb hx.1, hx.2⟩
    · exact measure_ne_top_of_subset (sep_subset _ _) measure_Icc_lt_top.ne
  have hmom : ∫ s, s ^ (n + 1) ∂ν =
      (∫ s, s ^ (n + 1) * logSmallestDenominatorDensity s) * (b - a) := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hη.aemeasurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_mul_const]
    simp_rw [ENNReal.toReal_ofReal (hη0 _), smul_eq_mul]
    congr with s
    ring
  rw [← hmom]
  refine (tendsto_integral_pow_of_outerRay htail hlim n).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact integral_map (measurable_normalizedLog hδ).aemeasurable (by fun_prop)

end

end MetaMathlibExt
