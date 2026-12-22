/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Analysis.SineIntegral

/-!
# Sampling powers of the sinc function

Compare the cosine sum with its integral up to the same cutoff, giving the zero sample
half weight. For the first power, both are differences of primitives. The discrete
primitive is controlled by the second mean value theorem, the continuous one by the
Dirichlet integral. Each additional power amounts to integrating the discrepancy over
a translated interval. Dominated convergence then allows even the critical spacing:
only the endpoints of the interval can reach the first discontinuities at `±2π`.
-/

namespace MetaMathlibExt

open Real MeasureTheory Filter Set Topology
open MathlibExt.Analysis.SineIntegral

noncomputable section

/-- Primitive of half the Dirichlet kernel, vanishing at the origin. -/
private def primitive (N : ℕ) (x : ℝ) :=
  x / 2 + ∑ n ∈ Finset.range N, sin (↑(n + 1) * x) / ↑(n + 1)

private lemma primitive_reflect (N : ℕ) (x : ℝ) :
    primitive N (2 * π - x) = π - primitive N x := by
  simp only [primitive, mul_sub, sin_nat_mul_two_pi_sub, neg_div, Finset.sum_neg_distrib]
  ring

private lemma half_kernel (N : ℕ) (x : ℝ) :
    2 * sin (x / 2) * (1 / 2 + ∑ n ∈ Finset.range N, cos (↑(n + 1) * x)) =
      sin ((N + 1 / 2) * x) := by
  induction N with
  | zero => simp; ring_nf
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih, ← eq_sub_iff_add_eq', sin_sub_sin]
    push_cast
    ring_nf

/-- Away from the origin, integrate the kernel back from `π`. The weight is decreasing,
so only a single interval integral of a sine is needed. -/
private lemma primitive_estimate (N : ℕ) {x : ℝ} (hx : 0 < x) (hxπ : x ≤ π) :
    |π / 2 - primitive N x| ≤ π / (x * (N + 1 / 2)) := by
  let r : ℝ := N + 1 / 2
  have hr : 0 < r := by unfold r; positivity
  have hs (u : ℝ) (hu : u ∈ Icc x π) : 0 < sin (u / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2, pi_pos])
  let w (u : ℝ) := (2 * sin (u / 2))⁻¹
  have hw : AntitoneOn w (Icc x π) := by
    intro u hu v hv huv
    apply (inv_le_inv₀ (mul_pos two_pos (hs v hv)) (mul_pos two_pos (hs u hu))).mpr
    apply mul_le_mul_of_nonneg_left _ two_pos.le
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1, pi_pos]) (by linarith [hv.2])
      (by linarith)
  have hwπ : 0 ≤ w π := inv_nonneg.mpr (by rw [sin_pi_div_two]; norm_num)
  obtain ⟨c, -, hc⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hxπ hwπ hw (g := fun u => sin (r * u)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hi : π / 2 - primitive N x = ∫ u in x..π, w u * sin (r * u) := by
    rw [intervalIntegral.integral_congr (g := fun u =>
        1 / 2 + ∑ n ∈ Finset.range N, cos (↑(n + 1) * u)) ?_]
    · rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
        smul_eq_mul, intervalIntegral.integral_finsetSum
          (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hcos (n : ℕ) : (∫ u in x..π, cos (↑(n + 1) * u)) =
          -(sin (↑(n + 1) * x) / ↑(n + 1)) := by
        rw [intervalIntegral.integral_comp_mul_left cos (by positivity), integral_cos,
          sin_nat_mul_pi, smul_eq_mul, zero_sub, mul_neg, div_eq_inv_mul]
      simp_rw [hcos, Finset.sum_neg_distrib]
      unfold primitive
      ring
    · intro u hu
      rw [uIcc_of_le hxπ] at hu
      change (2 * sin (u / 2))⁻¹ * sin (((N : ℝ) + 1 / 2) * u) = _
      rw [← half_kernel, inv_mul_cancel_left₀ (mul_pos two_pos (hs u hu)).ne']
  have hsin : x / π ≤ sin (x / 2) := by
    simpa using mul_le_sin (x := x / 2) (by positivity) (by linarith)
  rw [hi, hc, intervalIntegral.integral_comp_mul_left sin hr.ne', integral_sin, smul_eq_mul,
    abs_mul, abs_mul, abs_of_pos (show 0 < w x from inv_pos.mpr (mul_pos two_pos
      (hs x ⟨le_rfl, hxπ⟩))), abs_of_pos (inv_pos.mpr hr)]
  calc
    _ ≤ (2 * (x / π))⁻¹ * (r⁻¹ * 2) := by
      unfold w
      gcongr
      exact (abs_sub _ _).trans (by linarith [abs_cos_le_one (r * x), abs_cos_le_one (r * c)])
    _ = π / (x * r) := by field_simp

private lemma primitive_bound (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ π) :
    |primitive N x| ≤ 6 := by
  rcases le_or_gt (x * (N + 1 / 2)) 1 with h | h
  · unfold primitive
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ x / 2)]
    have hsum : |∑ n ∈ Finset.range N, sin (↑(n + 1) * x) / ↑(n + 1)| ≤ N * x := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (b := ∑ _n ∈ Finset.range N, x) ?_ (by simp)
      refine Finset.sum_le_sum fun n _ => ?_
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ↑(n + 1)), div_le_iff₀ (by positivity)]
      exact abs_sin_le_abs.trans (by rw [abs_of_nonneg (by positivity), mul_comm])
    linarith
  · have hx' : 0 < x := hx.lt_of_ne (by rintro rfl; norm_num at h)
    have he := (primitive_estimate N hx' hxπ).trans (div_le_self pi_pos.le h.le)
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he, pi_le_four])

private lemma primitive_limit {x : ℝ} (hx : 0 < x) (hxπ : x ≤ π) :
    Tendsto (fun N => primitive N x) atTop (𝓝 (π / 2)) := by
  have hr : Tendsto (fun N : ℕ => (N : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    ((tendsto_const_nhds (x := π)).div_atTop (hr.const_mul_atTop hx))
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact primitive_estimate N hx hxπ

private def residual (N : ℕ) (x : ℝ) := primitive N x - sineIntegral (x * N)

private lemma residual_neg (N : ℕ) (x : ℝ) : residual N (-x) = -residual N x := by
  simp only [residual, primitive, mul_neg, sin_neg, neg_div, Finset.sum_neg_distrib, neg_mul,
    sineIntegral_neg]
  ring

private lemma residual_bound (N : ℕ) (x : ℝ) (hx : |x| ≤ 2 * π) : |residual N x| ≤ 14 := by
  wlog h : 0 ≤ x generalizing x
  · simpa [residual_neg] using this (-x) (by simpa) (by linarith)
  have hp : |primitive N x| ≤ 10 := by
    rcases le_or_gt x π with hπ | hπ
    · exact (primitive_bound N h hπ).trans (by norm_num)
    · have h' := primitive_bound N (x := 2 * π - x) (by linarith [(abs_le.mp hx).2])
        (by linarith)
      rw [primitive_reflect] at h'
      exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h', pi_le_four, pi_pos])
  exact (abs_sub _ _).trans (by linarith [abs_sineIntegral_le (x * N)])

private lemma residual_limit (x : ℝ) (hx : |x| < 2 * π) :
    Tendsto (fun N => residual N x) atTop (𝓝 0) := by
  wlog h : 0 ≤ x generalizing x
  · simpa [residual_neg] using (this (-x) (by simpa) (by linarith)).neg
  rcases h.eq_or_lt with rfl | h
  · simp [residual, primitive, sineIntegral_zero]
  have hp : Tendsto (fun N => primitive N x) atTop (𝓝 (π / 2)) := by
    rcases le_or_gt x π with hπ | hπ
    · exact primitive_limit h hπ
    · have h' := primitive_limit (x := 2 * π - x) (by linarith [(abs_lt.mp hx).2]) (by linarith)
      simpa [primitive_reflect, show π - π / 2 = π / 2 by ring] using h'.const_sub π
  simpa [residual, Function.comp_def] using hp.sub
    (tendsto_sineIntegral_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h))

/-- The sample at frequency `y`, with the continuous value at zero. -/
private def wave (t y : ℝ) := t * sinc (y * t)

private lemma wave_eq (t : ℝ) {y : ℝ} (hy : y ≠ 0) : wave t y = sin (y * t) / y := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [wave]
  rw [wave, sinc_of_ne_zero (mul_ne_zero hy ht)]
  field_simp

private lemma cos_primitive (b y : ℝ) : (∫ u in (0 : ℝ)..b, cos (y * u)) = wave b y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [wave]
  rw [wave_eq b hy, intervalIntegral.integral_comp_mul_left cos hy, integral_cos,
    mul_zero, sin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]

private lemma cos_window (t x y : ℝ) :
    (∫ u in (x - t)..(x + t), cos (y * u)) = 2 * wave t y * cos (y * x) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [wave]; ring
  rw [wave_eq t hy, intervalIntegral.integral_comp_mul_left cos hy, integral_cos, smul_eq_mul,
    sin_sub_sin]
  ring_nf

/-- Difference between the half-weighted sum and the integral, both cut off at `N`. -/
private def gap (t : ℝ) (k N : ℕ) (x : ℝ) :=
  t ^ k / 2 + (∑ n ∈ Finset.range N, wave t ↑(n + 1) ^ k * cos (↑(n + 1) * x)) -
    ∫ y in (0 : ℝ)..N, wave t y ^ k * cos (y * x)

private lemma continuous_gap (t : ℝ) (k N : ℕ) : Continuous (gap t k N) := by
  unfold gap wave
  fun_prop

private lemma gap_zero_integral (t b : ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..b, gap t 0 N x) = residual N b := by
  simp only [gap, pow_zero, one_mul]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, intervalIntegral.integral_finsetSum
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral_intervalIntegral_swap]
  · simp_rw [cos_primitive]
    have hn (n : ℕ) := wave_eq b (y := ↑(n + 1)) (by positivity)
    simp_rw [hn]
    rw [residual, primitive, show (∫ y in (0 : ℝ)..N, wave b y) = sineIntegral (b * N) from
      integral_mul_sinc b N]
    ring
  · have hc : Continuous (fun p : ℝ × ℝ => cos (p.2 * p.1)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private lemma gap_succ (t : ℝ) (k N : ℕ) (x : ℝ) :
    gap t (k + 1) N x = (∫ u in (x - t)..(x + t), gap t k N u) / 2 := by
  have hw : Continuous (wave t) := by unfold wave; fun_prop
  have he (y : ℝ) : (∫ u in (x - t)..(x + t), wave t y ^ k * cos (y * u)) =
      2 * (wave t y ^ (k + 1) * cos (y * x)) := by
    rw [intervalIntegral.integral_const_mul, cos_window, pow_succ]
    ring
  unfold gap
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_finsetSum
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral_intervalIntegral_swap]
  · simp_rw [he, ← Finset.mul_sum, intervalIntegral.integral_const_mul]
    ring
  · have hc : Continuous (fun p : ℝ × ℝ => wave t p.2 ^ k * cos (p.2 * p.1)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private lemma gap_one (t : ℝ) (N : ℕ) (x : ℝ) :
    gap t 1 N x = (residual N (x + t) - residual N (x - t)) / 2 := by
  rw [gap_succ t 0, ← gap_zero_integral t, ← gap_zero_integral t]
  have hc := continuous_gap t 0 N
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (x - t))
    (hc.intervalIntegrable (x - t) (x + t)), add_sub_cancel_left]

/-- The bound holds on the closed range even for the first power. Convergence there
starts with the second power, since the two endpoints have measure zero. -/
private lemma gap_control {t : ℝ} (ht : 0 < t) (k : ℕ) (hk : 1 ≤ k) :
    (∃ B : ℝ, ∀ N x, |x| + k * t ≤ 2 * π → ‖gap t k N x‖ ≤ B) ∧
    ∀ x, |x| + k * t ≤ 2 * π → (k = 1 → |x| + k * t < 2 * π) →
      Tendsto (fun N => gap t k N x) atTop (𝓝 0) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, one_mul, gap_one, forall_const]
    constructor
    · refine ⟨14, fun N x hx => ?_⟩
      have h₁ := residual_bound N (x + t) (abs_le.mpr (by
        constructor <;> linarith [le_abs_self x, neg_le_abs x]))
      have h₂ := residual_bound N (x - t) (abs_le.mpr (by
        constructor <;> linarith [le_abs_self x, neg_le_abs x]))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith [abs_sub (residual N (x + t)) (residual N (x - t))]
    · intro x _ hx
      have h₁ := residual_limit (x + t) (abs_lt.mpr (by
        constructor <;> linarith [le_abs_self x, neg_le_abs x]))
      have h₂ := residual_limit (x - t) (abs_lt.mpr (by
        constructor <;> linarith [le_abs_self x, neg_le_abs x]))
      simpa using (h₁.sub h₂).div_const 2
  | succ k hk ih =>
    obtain ⟨⟨B, hb⟩, hl⟩ := ih
    have bound (N : ℕ) (x : ℝ) (hx : |x| + ↑(k + 1) * t ≤ 2 * π)
        (u : ℝ) (hu : u ∈ Ioc (x - t) (x + t)) : ‖gap t k N u‖ ≤ B := by
      apply hb
      push_cast at hx
      rw [← le_sub_iff_add_le, abs_le]
      constructor <;> linarith [hu.1, hu.2, le_abs_self x, neg_le_abs x]
    have hxle (x : ℝ) : x - t ≤ x + t := by linarith
    constructor
    · refine ⟨B * t, fun N x hx => ?_⟩
      rw [gap_succ, norm_div, Real.norm_of_nonneg two_pos.le, div_le_iff₀ two_pos]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
      · rw [uIoc_of_le (hxle x)]
        exact bound N x hx
      · rw [abs_of_nonneg (sub_nonneg.mpr (hxle x))]
        exact le_of_eq (by ring)
    · intro x hx _
      have h : Tendsto (fun N => ∫ u in Ioo (x - t) (x + t), gap t k N u) atTop
          (𝓝 (∫ _u in Ioo (x - t) (x + t), (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => B)
          (fun N => (continuous_gap t k N).aestronglyMeasurable) (integrable_const _) ?_ ?_
        · exact fun N => ae_restrict_of_forall_mem measurableSet_Ioo fun u hu =>
            bound N x hx u ⟨hu.1, hu.2.le⟩
        · refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_
          have hu' : |u| + k * t < 2 * π := by
            push_cast at hx
            rw [← lt_sub_iff_add_lt, abs_lt]
            constructor <;> linarith [hu.1, hu.2, le_abs_self x, neg_le_abs x]
          exact hl u hu'.le (fun _ => hu')
      simp only [gap_succ, intervalIntegral.integral_of_le (hxle x), integral_Ioc_eq_integral_Ioo]
      simpa using h.div_const 2

private lemma integral_wave_pow {t : ℝ} (ht : 0 < t) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) :
    (∫ y in (0 : ℝ)..N, wave t y ^ k) =
      t ^ (k - 1) * ∫ x in (0 : ℝ)..(t * N), (sin x / x) ^ k := by
  have he : (∫ y in (0 : ℝ)..N, wave t y ^ k) =
      ∫ y in (0 : ℝ)..N, t ^ k * (sin (t * y) / (t * y)) ^ k := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by positivity) fun y hy => ?_
    rw [wave, mul_comm y, sinc_of_ne_zero (mul_pos ht hy.1).ne', mul_pow]
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => (sin u / u) ^ k) ht.ne',
    mul_zero, smul_eq_mul, ← mul_assoc, ← div_eq_mul_inv]
  rw [show t ^ k / t = t ^ (k - 1) by
    exact (div_eq_iff ht.ne').mpr (by rw [← pow_succ, Nat.sub_add_cancel hk])]

end

/-- **Sums of powers of $\sin(nt)/n$.** Let $k \ge 1$ be a natural number, suppose that the
limit $L = \lim_{R \to \infty} \int_0^R (\sin x / x)^k \, dx$ exists, and let $t$ be a real
number with $0 < t < 2\pi$ if $k = 1$ and $0 \le t \le 2\pi/k$ if $k \ge 2$. Then the partial
sums of $\sum_{n \ge 1} \sin^k(nt)/n^k$ converge and

$$\sum_{n=1}^{\infty} \frac{\sin^k(nt)}{n^k} = t^{k-1} L - \frac{t^k}{2}.$$

For $k = 1$, the examples in `MathlibExtTest.NumberTheory.SincSampling` show that convergence
is conditional when $t \ne \pi$, whereas all summands vanish when $t = \pi$.

Source: Jan W. H. Swanepoel, *A Short Simple Probabilistic Proof of a Well Known Identity
and the Derivation of Related New Identities Involving the Bernoulli Numbers and the Euler
Numbers*, INTEGERS 25 (2025), Article A50, Proposition 4
(`integers-2025-A50-prop-4`) (not read; unverified).
Original attribution: A50, reference [18] (not read; unverified). -/
public theorem tendsto_sum_sin_pow_div_pow (k : ℕ) (hk : 1 ≤ k) (t : ℝ)
    (ht₁ : k = 1 → 0 < t ∧ t < 2 * Real.pi) (ht₂ : 2 ≤ k → 0 ≤ t ∧ t ≤ 2 * Real.pi / k)
    (L : ℝ) (hL : Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ k)
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        Real.sin ((n + 1 : ℝ) * t) ^ k / ((n : ℝ) + 1) ^ k) Filter.atTop
      (nhds (t ^ (k - 1) * L - t ^ k / 2)) := by
  have ht : 0 ≤ t := by
    rcases eq_or_ne k 1 with h | h
    · exact (ht₁ h).1.le
    · exact (ht₂ (by omega)).1
  rcases ht.eq_or_lt with rfl | ht
  · have hk' : k ≠ 1 := fun h => lt_irrefl _ (ht₁ h).1
    simp [zero_pow (show k ≠ 0 by omega), zero_pow (show k - 1 ≠ 0 by omega)]
  have hstrict : k = 1 → |(0 : ℝ)| + k * t < 2 * π := by
    rintro rfl
    simpa using (ht₁ rfl).2
  have hle : |(0 : ℝ)| + k * t ≤ 2 * π := by
    rcases eq_or_ne k 1 with h | h
    · exact (hstrict h).le
    · have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
      simpa [mul_comm t] using (le_div_iff₀ hk').mp (ht₂ (by omega)).2
  have hg := (gap_control ht k hk).2 0 hle hstrict
  have hi := (hL.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht)).const_mul (t ^ (k - 1))
  have h := (hg.add hi).sub_const (t ^ k / 2)
  rw [zero_add] at h
  refine h.congr fun N => ?_
  simp only [gap, mul_zero, cos_zero, mul_one, Function.comp_apply, integral_wave_pow ht k hk,
    sub_add_cancel, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [wave_eq t (by positivity), div_pow, Nat.cast_add, Nat.cast_one]

end MetaMathlibExt
