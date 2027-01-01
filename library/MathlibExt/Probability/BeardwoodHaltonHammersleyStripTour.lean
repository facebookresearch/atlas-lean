/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BeardwoodHaltonHammersley
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.Distributions.GammaLIntegral

/-!
# Steinerberger's upper bound for the Beardwood–Halton–Hammersley constant

This module proves that the Beardwood–Halton–Hammersley constant $\beta_2$ of the unit square
satisfies $\beta_2 \le 0.92117 - \frac{9}{16} \cdot 10^{-6}$.

Auxiliary results, all private to this module:

* `lintegral_stripWeight_le`: the integral of $2 (1 - d) e^{-3a} \sqrt{a^2 + d^2}$ over
  $a > 0$, $0 < d < 1$ is at most $0.1772791$;
* `exists_strip_tour`: a bound for the length of the shortest closed tour through points sorted
  into $2M$ horizontal strips;
* `lintegral_tour_le`: a bound for the expected length of the shortest closed tour through
  $12 M^2$ independent uniform points of the unit square.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted

/-! ### Polynomial bounds for the square root and the exponential -/

/-- The coefficients of the polynomial of degree five that has the same value and the same
derivative as $\sqrt{1 + u}$ at the three points $u$ where $\sqrt{1 + u}$ is $25/24$, $7/6$ and
$4/3$. -/
private noncomputable def rootCoeff : ℕ → ℝ
  | 0 => 1736975984864533 / 1736971630443000
  | 1 => 868344886461213 / 1736971630443000
  | 2 => -215481882013272 / 1736971630443000
  | 3 => 99918646889040 / 1736971630443000
  | 4 => -44182083889152 / 1736971630443000
  | 5 => 10947763961856 / 1736971630443000
  | _ => 0

/-- The polynomial with coefficients `rootCoeff`. -/
private noncomputable def rootPoly (u : ℝ) : ℝ := ∑ k ∈ Finset.range 6, rootCoeff k * u ^ k

private lemma continuous_rootPoly : Continuous rootPoly := by unfold rootPoly; fun_prop

private lemma sqrt_le_rootPoly {u : ℝ} (hu : 0 ≤ u) : √(1 + u) ≤ rootPoly u := by
  have hr := Real.sqrt_nonneg (1 + u)
  have hu' : u = √(1 + u) ^ 2 - 1 := by rw [Real.sq_sqrt (by linarith)]; ring
  generalize √(1 + u) = r at hr hu'
  have h : rootPoly u - r = (r - 25 / 24) ^ 2 * (r - 7 / 6) ^ 2 * (r - 4 / 3) ^ 2 *
      (10947763961856 * r ^ 4 + 77546661396480 * r ^ 3 + 221966420898816 * r ^ 2 +
        312469434086400 * r + 189709283831040) / 1736971630443000 := by
    rw [hu']
    simp only [rootPoly, Finset.sum_range_succ, Finset.sum_range_zero, rootCoeff]
    ring
  exact sub_nonneg.1 (h ▸ by positivity)

private lemma sqrt_add_sq_le {x y : ℝ} (hy : 0 < y) :
    √(x ^ 2 + y ^ 2) ≤ y * rootPoly ((x / y) ^ 2) := by
  have h : x ^ 2 + y ^ 2 = y ^ 2 * (1 + (x / y) ^ 2) := by field_simp; ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy.le]
  exact mul_le_mul_of_nonneg_left (sqrt_le_rootPoly (sq_nonneg _)) hy.le

/-- The Taylor polynomial of degree 16 of $e^{-3x}$ at $0$. -/
private noncomputable def expPoly (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 17, (-3) ^ i / (i.factorial : ℝ) * x ^ i

private lemma continuous_expPoly : Continuous expPoly := by unfold expPoly; fun_prop

private lemma exp_le_expPoly {x : ℝ} (hx : 0 ≤ x) : Real.exp (-(3 * x)) ≤ expPoly x := by
  let D (y : ℝ) := 3 * (3 * y) ^ 16 / (Nat.factorial 16 : ℝ) * Real.exp (3 * y)
  have hd (y : ℝ) : HasDerivAt (fun y => expPoly y * Real.exp (3 * y)) (D y) y := by
    have h1 : HasDerivAt expPoly
        (∑ i ∈ Finset.range 17, (-3) ^ i / (i.factorial : ℝ) * (i * y ^ (i - 1))) y := by
      unfold expPoly
      exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i y).const_mul _
    refine (h1.mul ((hasDerivAt_id y).const_mul 3).exp).congr_deriv ?_
    simp only [D, expPoly, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, id]
    push_cast
    ring
  have h := monotone_of_hasDerivAt_nonneg hd (fun y => by dsimp only [D]; positivity) hx
  have h0 : expPoly 0 = 1 := by simp [expPoly, Finset.sum_range_succ]
  simp only [h0, mul_zero, Real.exp_zero, mul_one] at h
  rwa [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]

private lemma expPoly_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ expPoly x :=
  (Real.exp_nonneg _).trans (exp_le_expPoly hx)

/-! ### Integrals of the bounding polynomials -/

/-- The integral of $s^i p(s^2)$ over $[0, 1]$, where $p$ is the polynomial `rootPoly`. -/
private noncomputable def moment (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range 6, rootCoeff k / ((2 * k + i : ℕ) + 1)

private lemma integral_rootPoly (i : ℕ) :
    ∫ s in (0 : ℝ)..1, s ^ i * rootPoly (s ^ 2) = moment i := by
  have h (s : ℝ) : s ^ i * rootPoly (s ^ 2) =
      ∑ k ∈ Finset.range 6, rootCoeff k * s ^ (2 * k + i) := by
    rw [rootPoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [moment, intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv]

private lemma integral_expPoly_mul {d : ℝ} (hd : 0 < d) :
    ∫ a in (0 : ℝ)..d, expPoly a * (d * rootPoly ((a / d) ^ 2)) =
      ∑ i ∈ Finset.range 17, (-3) ^ i / (i.factorial : ℝ) * moment i * d ^ (i + 2) := by
  let f (s : ℝ) := ∑ i ∈ Finset.range 17,
    (-3) ^ i / (i.factorial : ℝ) * d ^ (i + 1) * (s ^ i * rootPoly (s ^ 2))
  have h (a : ℝ) : expPoly a * (d * rootPoly ((a / d) ^ 2)) = f (a / d) := by
    simp only [f, expPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow a d i]
    field_simp
    ring
  have hc := continuous_rootPoly
  rw [intervalIntegral.integral_congr fun a _ => h a, intervalIntegral.integral_comp_div f hd.ne',
    zero_div, div_self hd.ne', intervalIntegral.integral_finsetSum fun k _ =>
      (Continuous.intervalIntegrable (by fun_prop) _ _), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_rootPoly]
  ring

private lemma integral_linear_mul {a : ℝ} (ha : 0 < a) :
    ∫ d in (0 : ℝ)..a, 2 * (1 - d) * (a * rootPoly ((d / a) ^ 2)) =
      2 * moment 0 * a ^ 2 - 2 * moment 1 * a ^ 3 := by
  let f (s : ℝ) := 2 * a * (s ^ 0 * rootPoly (s ^ 2)) - 2 * a ^ 2 * (s ^ 1 * rootPoly (s ^ 2))
  have h (d : ℝ) : 2 * (1 - d) * (a * rootPoly ((d / a) ^ 2)) = f (d / a) := by
    dsimp only [f]
    field_simp
  have hc := continuous_rootPoly
  rw [intervalIntegral.integral_congr fun d _ => h d, intervalIntegral.integral_comp_div f ha.ne',
    zero_div, div_self ha.ne', intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rootPoly, integral_rootPoly, smul_eq_mul]
  ring

private lemma integral_unit_mul (a : ℝ) :
    ∫ d in (0 : ℝ)..1, 2 * (1 - d) * (a * rootPoly ((d / a) ^ 2)) =
      ∑ k ∈ Finset.range 6, rootCoeff k * a / (a ^ 2) ^ k * (1 / ((2 * k + 1) * (k + 1))) := by
  have h (d : ℝ) : 2 * (1 - d) * (a * rootPoly ((d / a) ^ 2)) = ∑ k ∈ Finset.range 6,
      rootCoeff k * a / (a ^ 2) ^ k * (2 * d ^ (2 * k) - 2 * d ^ (2 * k + 1)) := by
    rw [rootPoly, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, div_pow]
    ring
  rw [intervalIntegral.integral_congr fun d _ => h d, intervalIntegral.integral_finsetSum
    fun k _ => (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  congr 1
  push_cast
  field_simp
  norm_num
  ring

private lemma integral_sum_pow (c A B : ℕ → ℝ) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ Finset.range n, c i * (A i * x ^ (i + 2) - B i * x ^ (i + 3)) =
      ∑ i ∈ Finset.range n, c i * (A i / (i + 3) - B i / (i + 4)) := by
  rw [intervalIntegral.integral_finsetSum
    fun k _ => (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  push_cast
  ring

private lemma lintegral_ofReal_Ioo {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ x ∈ Ioo a b, 0 ≤ g x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (g x) = ENNReal.ofReal (∫ x in a..b, g x) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall h0)

private lemma lintegral_Ioo_ite {a b : ℝ} (hb : b ≤ a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo 0 a, (if x < b then g x else 0) = ∫⁻ x in Ioo 0 b, g x := by
  have h : (fun x => if x < b then g x else 0) = (Iio b).indicator g := rfl
  rw [h, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioo, min_eq_left hb]

/-! ### The strip integral -/

/-- The function $2 (1 - d) e^{-3a} \sqrt{a^2 + d^2}$, with values in $[0, \infty]$. -/
private noncomputable def stripWeight (a d : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (1 - d) * (Real.exp (-(3 * a)) * √(a ^ 2 + d ^ 2)))

private lemma lintegral_stripWeight_square_le :
    ∫⁻ a in Ioo (0 : ℝ) 1, ∫⁻ d in Ioo (0 : ℝ) 1, stripWeight a d ≤
      ENNReal.ofReal (15412548 / 10 ^ 8) := by
  have hc := continuous_rootPoly
  have he := continuous_expPoly
  let g₁ (a d : ℝ) := 2 * (1 - d) * (expPoly a * (d * rootPoly ((a / d) ^ 2)))
  let g₂ (a d : ℝ) := expPoly a * (2 * (1 - d) * (a * rootPoly ((d / a) ^ 2)))
  have hg₁ {a d : ℝ} (ha : 0 ≤ a) (hd : d ∈ Ioo (0 : ℝ) 1) : 0 ≤ g₁ a d :=
    mul_nonneg (by linarith [hd.2]) (mul_nonneg (expPoly_nonneg ha)
      ((Real.sqrt_nonneg _).trans (sqrt_add_sq_le (x := a) hd.1)))
  have hg₂ {a d : ℝ} (ha : 0 < a) (hd : d ≤ 1) : 0 ≤ g₂ a d :=
    mul_nonneg (expPoly_nonneg ha.le) (mul_nonneg (by linarith)
      ((Real.sqrt_nonneg _).trans (sqrt_add_sq_le (x := d) ha)))
  have hle {a d : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1) (hne : d ≠ a) :
      stripWeight a d ≤ (if a < d then ENNReal.ofReal (g₁ a d) else 0) +
        (if d < a then ENNReal.ofReal (g₂ a d) else 0) := by
    have h {b : ℝ} (hb : √(a ^ 2 + d ^ 2) ≤ b) := mul_le_mul_of_nonneg_left
      (mul_le_mul (exp_le_expPoly ha.1.le) hb (Real.sqrt_nonneg _) (expPoly_nonneg ha.1.le))
      (by linarith [hd.2] : 0 ≤ 2 * (1 - d))
    rcases lt_or_gt_of_ne hne with hda | had
    · rw [ite_eq_right hda.not_gt, ite_eq_left hda, zero_add]
      refine ENNReal.ofReal_le_ofReal ((h ?_).trans_eq (mul_left_comm ..))
      exact add_comm (d ^ 2) (a ^ 2) ▸ sqrt_add_sq_le ha.1
    · rw [ite_eq_left had, ite_eq_right had.not_gt, add_zero]
      exact ENNReal.ofReal_le_ofReal (h (sqrt_add_sq_le hd.1))
  have hm : Measurable fun p : ℝ × ℝ => if p.1 < p.2 then ENNReal.ofReal (g₁ p.1 p.2) else 0 :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
  have h₁ : ∫⁻ a in Ioo (0 : ℝ) 1, ∫⁻ d in Ioo (0 : ℝ) 1,
      (if a < d then ENNReal.ofReal (g₁ a d) else 0) ≤ ENNReal.ofReal (8789498 / 10 ^ 8) := by
    have hin (d : ℝ) (hd : d ∈ Ioo (0 : ℝ) 1) : ∫ a in (0 : ℝ)..d, g₁ a d =
        ∑ i ∈ Finset.range 17, (-3) ^ i / (i.factorial : ℝ) *
          (2 * moment i * d ^ (i + 2) - 2 * moment i * d ^ (i + 3)) := by
      rw [intervalIntegral.integral_const_mul, integral_expPoly_mul hd.1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [lintegral_lintegral_swap hm.aemeasurable, setLIntegral_congr_fun measurableSet_Ioo
      fun d hd => by rw [lintegral_Ioo_ite hd.2.le, lintegral_ofReal_Ioo hd.1.le (by fun_prop)
        fun a ha => hg₁ ha.1.le hd, hin d hd], lintegral_ofReal_Ioo zero_le_one (by fun_prop)
      fun d hd => hin d hd ▸ intervalIntegral.integral_nonneg hd.1.le fun a ha => hg₁ ha.1 hd,
      integral_sum_pow]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num [Finset.sum_range_succ, moment, rootCoeff, Nat.factorial]
  have h₂ : ∫⁻ a in Ioo (0 : ℝ) 1, ∫⁻ d in Ioo (0 : ℝ) 1,
      (if d < a then ENNReal.ofReal (g₂ a d) else 0) ≤ ENNReal.ofReal (6623050 / 10 ^ 8) := by
    have hin (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : ∫ d in (0 : ℝ)..a, g₂ a d =
        ∑ i ∈ Finset.range 17, (-3) ^ i / (i.factorial : ℝ) *
          (2 * moment 0 * a ^ (i + 2) - 2 * moment 1 * a ^ (i + 3)) := by
      rw [intervalIntegral.integral_const_mul, integral_linear_mul ha.1, expPoly, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [setLIntegral_congr_fun measurableSet_Ioo fun a ha => by rw [lintegral_Ioo_ite ha.2.le,
        lintegral_ofReal_Ioo ha.1.le (by fun_prop) fun d hd => hg₂ ha.1 (hd.2.trans ha.2).le,
        hin a ha], lintegral_ofReal_Ioo zero_le_one (by fun_prop) fun a ha => hin a ha ▸
      intervalIntegral.integral_nonneg ha.1.le fun d hd => hg₂ ha.1 (hd.2.trans ha.2.le),
      integral_sum_pow]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num [Finset.sum_range_succ, moment, rootCoeff, Nat.factorial]
  calc
    _ ≤ ∫⁻ a in Ioo (0 : ℝ) 1, ((∫⁻ d in Ioo (0 : ℝ) 1,
        (if a < d then ENNReal.ofReal (g₁ a d) else 0)) + ∫⁻ d in Ioo (0 : ℝ) 1,
        (if d < a then ENNReal.ofReal (g₂ a d) else 0)) := by
      refine setLIntegral_mono' measurableSet_Ioo fun a ha => ?_
      refine le_of_le_of_eq (lintegral_mono_ae ?_)
        (lintegral_add_left (hm.comp (measurable_prodMk_left (x := a))) _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (Measure.ae_ne volume a)] with d hd hne using hle ha hd hne
    _ ≤ ENNReal.ofReal (8789498 / 10 ^ 8) + ENNReal.ofReal (6623050 / 10 ^ 8) := by
      rw [lintegral_add_left hm.lintegral_prod_right']
      exact add_le_add h₁ h₂
    _ = _ := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

/-- An upper bound for the integral of $2 (1 - d) \sqrt{a^2 + d^2}$ over $0 < d < 1$ when
$a \ge 1$. -/
private noncomputable def tailRate (a : ℝ) : ℝ :=
  rootCoeff 0 * a + 1 / (12 * a) + 1 / 684 / a ^ 2 - 454 / 35625 / a ^ 3 + 3 / 625 / a ^ 4

private lemma tailRate_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ tailRate a := by
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ a = 1 + v := ⟨a - 1, by linarith, by ring⟩
  simp only [tailRate, rootCoeff]
  field_simp
  ring_nf
  positivity

private lemma sum_le_tailRate {a : ℝ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.range 6, rootCoeff k * a / (a ^ 2) ^ k * (1 / ((2 * k + 1) * (k + 1))) ≤
      tailRate a := by
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ a = 1 + v := ⟨a - 1, by linarith, by ring⟩
  simp only [tailRate, Finset.sum_range_succ, Finset.sum_range_zero, rootCoeff]
  push_cast
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

private lemma lintegral_stripWeight_tail_le :
    ∫⁻ a in Ioi (1 : ℝ), ∫⁻ d in Ioo (0 : ℝ) 1, stripWeight a d ≤
      ENNReal.ofReal (Real.exp (-3) * (rootCoeff 0 * (4 / 9) + 1 / 36 - 1 / 114 + 1 / 625)) := by
  have hrow (a : ℝ) (ha : a ∈ Ioi (1 : ℝ)) : ∫⁻ d in Ioo (0 : ℝ) 1, stripWeight a d ≤
      ENNReal.ofReal (Real.exp (-(3 * a)) * tailRate a) := by
    have ha0 : 0 < a := zero_lt_one.trans ha
    have hc := continuous_rootPoly
    calc
      _ ≤ ∫⁻ d in Ioo (0 : ℝ) 1, ENNReal.ofReal
          (Real.exp (-(3 * a)) * (2 * (1 - d) * (a * rootPoly ((d / a) ^ 2)))) := by
        refine setLIntegral_mono' measurableSet_Ioo fun d hd => ENNReal.ofReal_le_ofReal ?_
        rw [mul_left_comm, add_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sqrt_add_sq_le ha0)
          (by linarith [hd.2])) (Real.exp_nonneg _)
      _ = ENNReal.ofReal (Real.exp (-(3 * a)) * ∑ k ∈ Finset.range 6,
          rootCoeff k * a / (a ^ 2) ^ k * (1 / ((2 * k + 1) * (k + 1)))) := by
        rw [lintegral_ofReal_Ioo zero_le_one (by fun_prop) fun d hd => mul_nonneg
          (Real.exp_nonneg _) (mul_nonneg (by linarith [hd.2]) ((Real.sqrt_nonneg _).trans
            (sqrt_add_sq_le (x := d) ha0))), intervalIntegral.integral_const_mul,
          integral_unit_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (sum_le_tailRate ha.le) (Real.exp_nonneg _))
  let W (a : ℝ) := -(Real.exp (-(3 * a)) *
    (rootCoeff 0 * (a / 3 + 1 / 9) + 1 / 36 / a - 1 / 114 / a ^ 2 + 1 / 625 / a ^ 3))
  have hW (a : ℝ) (ha : a ∈ Ici (1 : ℝ)) :
      HasDerivAt W (Real.exp (-(3 * a)) * tailRate a) a := by
    have ha0 : a ≠ 0 := (zero_lt_one.trans_le ha).ne'
    have h1 : HasDerivAt (fun a => Real.exp (-(3 * a))) (Real.exp (-(3 * a)) * -(3 * 1)) a :=
      ((hasDerivAt_id a).const_mul 3).neg.exp
    have h2 := ((((((hasDerivAt_id a).div_const 3).add_const (1 / 9)).const_mul
      (rootCoeff 0)).add ((hasDerivAt_const a (1 / 36 : ℝ)).div (hasDerivAt_id a) ha0)).sub
      ((hasDerivAt_const a (1 / 114 : ℝ)).div (hasDerivAt_pow 2 a) (pow_ne_zero 2 ha0))).add
      ((hasDerivAt_const a (1 / 625 : ℝ)).div (hasDerivAt_pow 3 a) (pow_ne_zero 3 ha0))
    refine (h1.mul h2).neg.congr_deriv ?_
    simp only [tailRate, id, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
    field_simp
    ring
  have hpos (a : ℝ) (ha : a ∈ Ioi (1 : ℝ)) : 0 ≤ Real.exp (-(3 * a)) * tailRate a :=
    mul_nonneg (Real.exp_nonneg _) (tailRate_nonneg ha.le)
  have hlim : Tendsto W atTop (𝓝 0) := by
    have h3 : Tendsto (fun a : ℝ => 3 * a) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp h3
    have hx := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h3
    have hi (n : ℕ) (hn : n ≠ 0) (c : ℝ) : Tendsto (fun a : ℝ => c / a ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn)
    have h := ((hx.const_mul (rootCoeff 0 / 9)).add (he.mul ((((hi 1 one_ne_zero (1 / 36)).sub
      (hi 2 two_ne_zero (1 / 114))).add (hi 3 three_ne_zero (1 / 625))).const_add
      (rootCoeff 0 / 9)))).neg
    simp only [mul_zero, zero_mul, add_zero, neg_zero] at h
    refine h.congr fun a => ?_
    simp only [W, Function.comp_apply, pow_one]
    ring
  refine (setLIntegral_mono' measurableSet_Ioi hrow).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hW hpos hlim)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hpos)),
    integral_Ioi_of_hasDerivAt_of_nonneg' hW hpos hlim]
  congr 1
  simp only [W]
  norm_num

private lemma lintegral_stripWeight_le :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioo (0 : ℝ) 1, stripWeight a d ≤
      ENNReal.ofReal (1772791 / 10 ^ 7) := by
  have he : Real.exp (-3) ≤ 497870684 / 10 ^ 10 := by
    have h := Real.exp_one_gt_d9
    rw [show (-3 : ℝ) = -((3 : ℕ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul,
      inv_le_comm₀ (by positivity) (by norm_num)]
    exact (by norm_num : (497870684 / 10 ^ 10 : ℝ)⁻¹ ≤ 2.7182818283 ^ 3).trans (by gcongr)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), lintegral_union measurableSet_Ioi
    (Ioc_disjoint_Ioi le_rfl), ← restrict_Ioo_eq_restrict_Ioc]
  refine (add_le_add lintegral_stripWeight_square_le lintegral_stripWeight_tail_le).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by simp only [rootCoeff]; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [rootCoeff]
  linarith

/-! ### Closed tours through horizontal strips -/

/-- The point of the Euclidean plane with coordinates `z.1` and `z.2`. -/
private noncomputable def planePoint (z : ℝ × ℝ) : PlanarPoint := WithLp.toLp 2 ![z.1, z.2]

private lemma dist_planePoint (p q : ℝ × ℝ) :
    dist (planePoint p) (planePoint q) = √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  simp [planePoint, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]

private lemma dist_planePoint_le (p q : ℝ × ℝ) :
    dist (planePoint p) (planePoint q) ≤ |p.1 - q.1| + |p.2 - q.2| := by
  rw [dist_planePoint, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_abs (p.1 - q.1), sq_abs (p.2 - q.2),
    mul_nonneg (abs_nonneg (p.1 - q.1)) (abs_nonneg (p.2 - q.2))]

private lemma walkCost_reverse (a b : PlanarPoint) (l : List PlanarPoint) :
    walkCost a l.reverse b = walkCost b l a := by
  induction l generalizing b with
  | nil => exact dist_comm a b
  | cons x l ih =>
    rw [List.reverse_cons, splice_cost, ih, walkCost, walkCost, dist_comm x b, add_comm]

open scoped Classical in
/-- The sum of the distances from `v i` to `v j` over the pairs `i`, `j` in `S` such that
`x i < x j` and no `k` in `S` satisfies `x i < x k < x j`. -/
private noncomputable def stepSum {ι : Type*} (v : ι → PlanarPoint) (x : ι → ℝ)
    (S : Finset ι) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S,
    if x i < x j ∧ ∀ k ∈ S, ¬(x i < x k ∧ x k < x j) then dist (v i) (v j) else 0

private lemma stepSum_nonneg {ι : Type*} (v : ι → PlanarPoint) (x : ι → ℝ) (S : Finset ι) :
    0 ≤ stepSum v x S :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

private lemma stepSum_insert {ι : Type*} [DecidableEq ι] (v : ι → PlanarPoint) (x : ι → ℝ)
    {S : Finset ι} {a j : ι} (ha : a ∉ S) (hj : j ∈ S) (hja : x j < x a)
    (hmax : ∀ k ∈ S, x k ≤ x j) :
    stepSum v x S + dist (v j) (v a) ≤ stepSum v x (insert a S) := by
  classical
  let f (i k : ι) (T : Finset ι) : ℝ :=
    if x i < x k ∧ ∀ l ∈ T, ¬(x i < x l ∧ x l < x k) then dist (v i) (v k) else 0
  have hf (i k T) : 0 ≤ f i k T := by dsimp only [f]; split_ifs <;> positivity
  have h1 : f j a (insert a S) = dist (v j) (v a) := by
    refine ite_eq_left ⟨hja, fun k hk h => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact lt_irrefl _ h.2
    · exact (hmax k hk).not_gt h.1
  have h2 (i k) (hk : k ∈ S) : f i k (insert a S) = f i k S := by
    have : (∀ l ∈ insert a S, ¬(x i < x l ∧ x l < x k)) ↔ ∀ l ∈ S, ¬(x i < x l ∧ x l < x k) := by
      simp only [Finset.forall_mem_insert, and_iff_right_iff_imp]
      exact fun _ h => ((hmax k hk).trans_lt hja).not_gt h.2
    simp only [f, this]
  change ∑ i ∈ S, ∑ k ∈ S, f i k S + _ ≤ ∑ i ∈ insert a S, ∑ k ∈ insert a S, f i k (insert a S)
  rw [Finset.sum_insert ha, ← h1]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun k _ => hf ..) ?_
  simp_rw [Finset.sum_insert ha, Finset.sum_add_distrib]
  rw [add_comm]
  exact add_le_add (Finset.single_le_sum (f := fun i => f i a (insert a S)) (fun i _ => hf ..) hj)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => (h2 i k hk).symm).le

private lemma exists_sorted_walk {ι : Type*} (v : ι → PlanarPoint) {x : ι → ℝ}
    (hx : Function.Injective x) (S : Finset ι) (hS : S.Nonempty) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ l : List PlanarPoint, (∀ k ∈ S, v k ∈ l) ∧
      (∀ k ∈ S, x i ≤ x k ∧ x k ≤ x j) ∧
      ∀ a b, walkCost a l b ≤ dist a (v i) + stepSum v x S + dist (v j) b := by
  classical
  induction S using Finset.induction_on_max_value x with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a S ha hmax ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨a, by simp, a, by simp, [v a], by simp, by simp, fun c b => ?_⟩
      simp only [walkCost]
      linarith [stepSum_nonneg v x (insert a ∅)]
    · obtain ⟨i, hi, j, hj, l, hl, hj', hw⟩ := ih hne
      have hja : x j < x a := lt_of_le_of_ne (hmax j hj) fun h => ha (hx h ▸ hj)
      refine ⟨i, Finset.mem_insert_of_mem hi, a, Finset.mem_insert_self _ _, l ++ [v a], ?_,
        (Finset.forall_mem_insert _ _ _).2 ⟨⟨hmax i hi, le_rfl⟩, fun k hk =>
          ⟨(hj' k hk).1, hmax k hk⟩⟩, fun c b => ?_⟩
      · simpa [Finset.forall_mem_insert] using fun k hk => Or.inl (hl k hk)
      · rw [splice_cost, walkCost]
        linarith [hw c (v a), stepSum_insert v x ha hj hja fun k hk => (hj' k hk).2]

private lemma exists_strip_walk {n : ℕ} (z : Fin n → ℝ × ℝ) (h01 : ∀ k, (z k).1 ∈ Icc (0 : ℝ) 1)
    (hx : Function.Injective fun k => (z k).1) (S : Finset (Fin n)) {c h : ℝ} (hh : 0 ≤ h)
    (hc : ∀ k ∈ S, |(z k).2 - c| ≤ h) :
    ∃ (l : List PlanarPoint) (g g' : ℝ), (∀ k ∈ S, planePoint (z k) ∈ l) ∧
      (∀ k ∈ S, g ≤ (z k).1 ∧ g' ≤ 1 - (z k).1) ∧ g ≤ 1 ∧ g' ≤ 1 ∧
      walkCost (planePoint (0, c)) l (planePoint (1, c)) ≤
        g + g' + stepSum (fun k => planePoint (z k)) (fun k => (z k).1) S + 2 * h := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine ⟨[], 1, 0, by simp, by simp, le_rfl, zero_le_one, ?_⟩
    rw [walkCost, dist_planePoint]
    simp [stepSum, hh]
  · obtain ⟨i, hi, j, hj, l, hl, hmin, hw⟩ :=
      exists_sorted_walk (fun k => planePoint (z k)) hx S hS
    refine ⟨l, (z i).1, 1 - (z j).1, hl, fun k hk => ⟨(hmin k hk).1, by linarith [(hmin k hk).2]⟩,
      (h01 i).2, by linarith [(h01 j).1], (hw _ _).trans ?_⟩
    have h1 := dist_planePoint_le (0, c) (z i)
    have h2 := dist_planePoint_le (z j) (1, c)
    have h3 := hc i hi
    rw [abs_sub_comm] at h3
    simp only [zero_sub, abs_neg, abs_of_nonneg (h01 i).1] at h1
    rw [abs_sub_comm (z j).1, abs_of_nonneg (sub_nonneg.2 (h01 j).2)] at h2
    linarith [hc j hj]

private lemma sum_range_two_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ s ∈ Finset.range (2 * M), f s = ∑ j : Fin M, (f (2 * j) + f (2 * j + 1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (2 * j) + f (2 * j + 1))]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

/-- Let finitely many points of $[0, 1] \times \mathbb{R}$ have distinct first coordinates and
labels $s < 2M$ such that the second coordinate of a point with label $s$ is within $1/(2M)$ of
$s/(2M)$. Then there are numbers $g_s, g'_s \le 1$ such that $g_s \le x \le 1 - g'_s$ for the first
coordinate $x$ of every point with label $s$, and the shortest closed tour through the points has
length at most $5 + \sum_{s < 2M} (g_s + g'_s + D_s)$, where $D_s$ is the `stepSum` of the points
with label $s$. -/
private lemma exists_strip_tour {n M : ℕ} (hM : 0 < M) (z : Fin n → ℝ × ℝ)
    (h01 : ∀ k, (z k).1 ∈ Icc (0 : ℝ) 1) (hx : Function.Injective fun k => (z k).1)
    (st : Fin n → ℕ) (hst : ∀ k, st k < 2 * M)
    (hy : ∀ k, |(z k).2 - st k / (2 * M : ℕ)| ≤ 1 / (2 * M : ℕ)) :
    ∃ g g' : ℕ → ℝ, (∀ k, g (st k) ≤ (z k).1 ∧ g' (st k) ≤ 1 - (z k).1) ∧
      (∀ s, g s ≤ 1 ∧ g' s ≤ 1) ∧ shortestTourLength (fun k => planePoint (z k)) ≤
        (∑ s ∈ Finset.range (2 * M), (g s + g' s + stepSum (fun k => planePoint (z k))
          (fun k => (z k).1) {k | st k = s})) + 5 := by
  have hm : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast (by omega : 0 < 2 * M)
  choose l g g' hl hg h1 h1' hw using fun s : ℕ => exists_strip_walk z h01 hx
    ({k | st k = s} : Finset (Fin n)) (c := s / (2 * M : ℕ))
    (by positivity : (0 : ℝ) ≤ 1 / (2 * M : ℕ))
    (fun k hk => by rw [← (Finset.mem_filter.1 hk).2]; exact hy k)
  refine ⟨g, g', fun k => hg (st k) k (by simp), fun s => ⟨h1 s, h1' s⟩, ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  let D (s : ℕ) := g s + g' s + stepSum (fun k => planePoint (z k)) (fun k => (z k).1)
    {k | st k = s}
  let A (s : ℕ) := planePoint (0, s / (2 * (t + 1) : ℕ))
  let B (s : ℕ) := planePoint (1, s / (2 * (t + 1) : ℕ))
  let u (j : Fin (t + 1)) := A (2 * j)
  let L (j : Fin (t + 1)) := l (2 * j) ++ B (2 * j) :: B (2 * j + 1) ::
    ((l (2 * j + 1)).reverse ++ [A (2 * j + 1)])
  have hdist (e a b : ℝ) : dist (planePoint (e, a)) (planePoint (e, b)) ≤ |a - b| :=
    (dist_planePoint_le _ _).trans (by simp)
  have hstep (e : ℝ) (s : ℕ) : dist (planePoint (e, (s + 1 : ℕ) / (2 * (t + 1) : ℕ)))
      (planePoint (e, s / (2 * (t + 1) : ℕ))) ≤ 1 / (2 * (t + 1) : ℕ) := by
    refine (hdist _ _ _).trans_eq ?_
    rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
  have hL (j : Fin (t + 1)) : walkCost (u j) (L j) (u j) ≤
      D (2 * j) + D (2 * j + 1) + 6 * (1 / (2 * (t + 1) : ℕ)) := by
    simp only [L, u, splice_cost, walkCost, walkCost_reverse]
    have h3 := hstep 1 (2 * j)
    rw [dist_comm] at h3
    linarith [hw (2 * j), hw (2 * j + 1), hstep 0 (2 * j)]
  have hbase : walkCost (u 0) (List.ofFn u) (u 0) ≤ 2 := by
    refine line_cost u (fun j => (hdist _ _ _).trans_eq ?_) ((hdist _ _ _).trans ?_)
    · rw [abs_sub_comm, ← sub_div]
      simp only [Fin.val_succ, Fin.val_castSucc]
      push_cast
      rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      field_simp
      ring
    · simp only [Fin.val_last, Fin.val_zero]
      push_cast
      rw [zero_div, sub_zero, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
  obtain ⟨k, -, hk, hcost⟩ := splice_family u L (u 0) (List.ofFn u)
    (fun j => List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)) Finset.univ
  refine (tour_le_walk _ (u 0) k fun i => ?_).trans ?_
  · have hi := hl (st i) i (by simp)
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (st i)
    all_goals
      have hjt : j < t + 1 := by have := hst i; omega
      refine hk ⟨j, hjt⟩ (Finset.mem_univ _) _ ?_
      simp only [L, ← hj, List.mem_append, List.mem_cons, List.mem_reverse, hi, true_or, or_true]
  · have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hL j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    have h6 : ((t + 1 : ℕ) : ℝ) * (6 * (1 / (2 * (t + 1) : ℕ))) = 3 := by
      push_cast
      field_simp
      norm_num
    rw [hcost, sum_range_two_mul]
    linarith

/-! ### Independent uniform points of the unit square -/

/-- The uniform law on $[0, 1)$. -/
private noncomputable abbrev unitLaw : Measure ℝ := volume.restrict (Ico 0 1)

private instance instIsProbabilityMeasureUnitLaw : IsProbabilityMeasure unitLaw :=
  ⟨by simp [unitLaw]⟩

/-- The uniform law on $[0, 1)^2$. -/
private noncomputable abbrev squareLaw : Measure (ℝ × ℝ) := unitLaw.prod unitLaw

private lemma squareLaw_eq_restrict : squareLaw =
    ((volume : Measure ℝ).prod volume).restrict (Ico 0 1 ×ˢ Ico 0 1) := Measure.prod_restrict ..

private lemma measurePreserving_toLp : MeasurePreserving
    (fun z : ℝ × ℝ => (WithLp.toLp 2 ![z.1, z.2] : EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

attribute [local instance] planarMeasurableSpace planarBorelSpace

private lemma measurePreserving_planePoint : MeasurePreserving planePoint := by
  have h := @MeasurePreserving.comp _ _ _ _ (_) _ _ _ _ _ _
    ((EuclideanSpace.basisFun (Fin 2) ℝ).measurePreserving_repr_symm (F := PlanarPoint))
    measurePreserving_toLp
  exact h

private lemma map_squareLaw : squareLaw.map planePoint = unitSquareUniformLaw := by
  have h := measurePreserving_planePoint
  have hs : MeasurableSet unitSquare := by
    have h (i : Fin 2) : Continuous fun x : PlanarPoint => x i := by fun_prop
    have hc := isClosed_iInter fun i => (isClosed_Icc (a := (0 : ℝ)) (b := 1)).preimage (h i)
    simpa only [unitSquare, ofPred_forall] using! hc.measurableSet
  have he : planePoint ⁻¹' unitSquare = Icc 0 1 ×ˢ Icc 0 1 := by
    ext z
    simp [planePoint, unitSquare, Fin.forall_fin_two, mem_prod, -Icc_prod_Icc]
  rw [unitSquareUniformLaw, ← h.map_eq, Measure.restrict_map h.measurable hs, he,
    Measure.volume_eq_prod, ← Measure.prod_restrict, squareLaw, unitLaw,
    restrict_Ico_eq_restrict_Icc]

/-- The coordinates of an infinite product of copies of `squareLaw`, as random points of the
Euclidean plane. -/
private noncomputable def planeRealization : IIDRealization unitSquareUniformLaw where
  Ω := ℕ → ℝ × ℝ
  measurableSpace := inferInstance
  probability := Measure.infinitePi fun _ => squareLaw
  points := fun i ω => planePoint (ω i)
  isIID := by
    have hm : Measurable planePoint := measurePreserving_planePoint.measurable
    refine ⟨inferInstance, ?_, fun i => hm.comp (measurable_pi_apply i),
      ProbabilityTheory.iIndepFun_infinitePi (X := fun _ => planePoint) fun _ => hm, fun i => ?_⟩
    · rw [← map_squareLaw]
      infer_instance
    · exact (Measure.map_map hm (measurable_pi_apply i)).symm.trans
        ((congrArg _ (Measure.infinitePi_map_eval (fun _ => squareLaw) i)).trans map_squareLaw)

private lemma normalized_eq {n : ℕ} (hn : 0 < n) (ω : ℕ → ℝ × ℝ) :
    normalizedTourLength planeRealization.points ω n =
      shortestTourLength (fun k : Fin n => planePoint (ω k)) / √n := by
  simp [normalizedTourLength, planeRealization, hn]

private lemma measurable_tour (n : ℕ) : Measurable fun z : Fin n → ℝ × ℝ =>
    ENNReal.ofReal (shortestTourLength fun k => planePoint (z k)) := by
  have h : Continuous (@shortestTourLength n) := by
    unfold shortestTourLength tourLength
    exact Continuous.finset_inf'_apply _ fun σ _ => by fun_prop
  exact ENNReal.measurable_ofReal.comp (h.comp (continuous_pi fun k => by
    unfold planePoint
    fun_prop)).measurable

private lemma measurePreserving_prefix (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → ℝ × ℝ) (i : Fin n) => ω i)
      (Measure.infinitePi fun _ => squareLaw) (Measure.pi fun _ => squareLaw) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

private lemma lintegral_two_coords {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SigmaFinite ν] {N : ℕ} (i : Fin (N + 2)) (j : Fin (N + 1))
    {Φ : α → α → (Fin N → α) → ℝ≥0∞}
    (hΦ : Measurable fun q : α × α × (Fin N → α) => Φ q.1 q.2.1 q.2.2) :
    ∫⁻ z, Φ (z i) (z (i.succAbove j)) (fun k => z (i.succAbove (j.succAbove k)))
        ∂Measure.pi (fun _ => ν) =
      ∫⁻ p, ∫⁻ q, ∫⁻ r, Φ p q r ∂Measure.pi (fun _ => ν) ∂ν ∂ν := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 2) => ν) i
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => ν) j
  have hw : Measurable fun q : α × (Fin (N + 1) → α) =>
      Φ q.1 (q.2 j) (fun k => q.2 (j.succAbove k)) :=
    hΦ.comp (measurable_fst.prodMk (h2.measurable.comp measurable_snd))
  refine (h1.lintegral_comp hw).trans ((lintegral_prod _ hw.aemeasurable).trans
    (lintegral_congr fun p => ?_))
  have hp : Measurable fun q : α × (Fin N → α) => Φ p q.1 q.2 := hΦ.comp measurable_prodMk_left
  exact (h2.lintegral_comp hp).trans (lintegral_prod _ hp.aemeasurable)

private lemma ae_mem_square_and_injective (N : ℕ) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin (N + 2) => squareLaw),
      (∀ k, (z k).1 ∈ Ico (0 : ℝ) 1 ∧ (z k).2 ∈ Ico (0 : ℝ) 1) ∧
        Function.Injective fun k => (z k).1 := by
  have h1 : ∀ᵐ p ∂squareLaw, p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 := by
    rw [squareLaw_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
  have h2 (i j : Fin (N + 2)) (hij : j ≠ i) :
      ∀ᵐ z ∂Measure.pi (fun _ : Fin (N + 2) => squareLaw), (z i).1 ≠ (z j).1 := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hij
    let Φ (p q : ℝ × ℝ) (_ : Fin N → ℝ × ℝ) : ℝ≥0∞ := {q : ℝ × ℝ | p.1 = q.1}.indicator 1 q
    have hΦ : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) × (Fin N → ℝ × ℝ) => Φ q.1 q.2.1 q.2.2 :=
      Measurable.indicator (s := {q : (ℝ × ℝ) × (ℝ × ℝ) × (Fin N → ℝ × ℝ) | q.1.1 = q.2.1.1})
        measurable_const (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst.fst)
    have h0 := lintegral_two_coords squareLaw i j hΦ
    rw [lintegral_congr fun p => (lintegral_congr_ae ?_).trans lintegral_zero, lintegral_zero] at h0
    · have hq : Measurable fun z : Fin (N + 2) → ℝ × ℝ =>
          (z i, z (i.succAbove j), fun k => z (i.succAbove (j.succAbove k))) := by fun_prop
      filter_upwards [(lintegral_eq_zero_iff (hΦ.comp hq)).1 h0] with z hz h
      simp [Φ, indicator, h] at hz
    · filter_upwards [(measurePreserving_fst (μ := unitLaw)
        (ν := unitLaw)).quasiMeasurePreserving.ae (Measure.ae_ne unitLaw p.1)] with q hq
      simp [Φ, indicator, hq.symm]
  filter_upwards [ae_all_iff.2 fun k => (measurePreserving_eval (fun _ : Fin (N + 2) => squareLaw)
    k).quasiMeasurePreserving.ae h1, ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_all_iff.2 (h2 i j)] with z hz hne
  exact ⟨hz, fun i j h => by_contra fun hij => hne i j (Ne.symm hij) h⟩

/-! ### Empty cells and horizontal gaps -/

/-- The rectangle $(a, b) \times [s/m, (s+1)/m)$. -/
private noncomputable def cell (m s : ℕ) (a b : ℝ) : Set (ℝ × ℝ) :=
  Ioo a b ×ˢ Ico (s / m : ℝ) ((s + 1) / m)

private lemma squareLaw_compl_cell_le {m s : ℕ} (hs : s < m) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    squareLaw (cell m s a b)ᶜ ≤ ENNReal.ofReal (Real.exp (-((b - a) / m))) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le s).trans_lt hs
  have hs1 : (s : ℝ) + 1 ≤ m := by exact_mod_cast hs
  have hc : MeasurableSet (cell m s a b) := measurableSet_Ioo.prod measurableSet_Ico
  have h : squareLaw (cell m s a b) = ENNReal.ofReal ((b - a) / m) := by
    rw [cell, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
      Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.2 (Ioo_subset_Ico_self.trans (Ico_subset_Ico ha hb)),
      inter_eq_left.2 (Ico_subset_Ico (by positivity) ((div_le_one hm).2 hs1)), Real.volume_Ioo,
      Real.volume_Ico, ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]
    congr 1
    ring
  rw [prob_compl_eq_one_sub hc, h, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (div_nonneg (sub_nonneg.2 hab) hm.le)]
  exact ENNReal.ofReal_le_ofReal (Real.one_sub_le_exp_neg _)

private lemma pi_avoid_cell_le {m s : ℕ} (hs : s < m) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (n : ℕ) :
    Measure.pi (fun _ : Fin n => squareLaw) {z | ∀ k, z k ∉ cell m s a b} ≤
      ENNReal.ofReal (Real.exp (-(n * ((b - a) / m)))) := by
  have h : {z : Fin n → ℝ × ℝ | ∀ k, z k ∉ cell m s a b} = univ.pi fun _ => (cell m s a b)ᶜ := by
    ext z
    simp
  rw [h, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_neg,
    Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
  exact pow_le_pow_left₀ zero_le (squareLaw_compl_cell_le hs ha hab hb) n

private lemma measurableSet_avoid {β : Type*} [MeasurableSpace β] {m s n : ℕ}
    {z : β → Fin n → ℝ × ℝ} {a b : β → ℝ} (hz : ∀ k, Measurable fun q => z q k)
    (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {q | ∀ k, z q k ∉ cell m s (a q) (b q)} := by
  have h (k : Fin n) : MeasurableSet {q | z q k ∈ cell m s (a q) (b q)} :=
    ((measurableSet_lt ha (hz k).fst).inter (measurableSet_lt (hz k).fst hb)).inter
      ((hz k).snd measurableSet_Ico)
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun k => (h k).compl

/-- The Lebesgue measure of the set of $t \in (0, 1)$ for which no `z k` lies in the rectangle
$(a(t), b(t)) \times [s/m, (s+1)/m)$. -/
private noncomputable def gap {n : ℕ} (m s : ℕ) (a b : ℝ → ℝ) (z : Fin n → ℝ × ℝ) : ℝ≥0∞ :=
  volume {t ∈ Ioo (0 : ℝ) 1 | ∀ k, z k ∉ cell m s (a t) (b t)}

private lemma measurableSet_gap (n m s : ℕ) {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {q : (Fin n → ℝ × ℝ) × ℝ | q.2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ k, q.1 k ∉ cell m s (a q.2) (b q.2)} :=
  (measurable_snd measurableSet_Ioo).inter
    (measurableSet_avoid (fun k => (measurable_pi_apply k).comp measurable_fst)
      (ha.comp measurable_snd) (hb.comp measurable_snd))

private lemma ofReal_le_gap {n m s : ℕ} {a b : ℝ → ℝ} {z : Fin n → ℝ × ℝ} {g : ℝ} (hg : g ≤ 1)
    (h : ∀ k, ∀ t ∈ Ioo 0 g, z k ∉ cell m s (a t) (b t)) : ENNReal.ofReal g ≤ gap m s a b z := by
  have hs : Ioo 0 g ⊆ {t ∈ Ioo (0 : ℝ) 1 | ∀ k, z k ∉ cell m s (a t) (b t)} :=
    fun t ht => ⟨⟨ht.1, ht.2.trans_le hg⟩, fun k => h k t ht⟩
  exact (by simp : ENNReal.ofReal g = volume (Ioo 0 g)).trans_le (measure_mono hs)

private lemma lintegral_gap_le {m s n : ℕ} (hs : s < m) (hn : 0 < n) {a b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ a t ∧ b t ≤ 1 ∧ b t - a t = t) :
    ∫⁻ z, gap m s a b z ∂Measure.pi (fun _ : Fin n => squareLaw) ≤ ENNReal.ofReal (m / n) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le s).trans_lt hs
  have hr : -((n : ℝ) / m) < 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact neg_neg_of_pos (by positivity)
  have hE := measurableSet_gap n m s ha hb
  calc
    _ = ∫⁻ t, Measure.pi (fun _ : Fin n => squareLaw)
        {z | t ∈ Ioo (0 : ℝ) 1 ∧ ∀ k, z k ∉ cell m s (a t) (b t)} := by
      exact (Measure.prod_apply hE).symm.trans (Measure.prod_apply_symm hE)
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(n / m) * t)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_mono fun t => ?_
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · obtain ⟨h1, h2, h3⟩ := hab t ht
        simp only [ht, true_and, indicator_of_mem (mem_Ioi.2 ht.1)]
        refine (pi_avoid_cell_le hs h1 (by linarith [ht.1]) h2 n).trans_eq ?_
        rw [h3]
        congr 2
        ring
      · simp [ht]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hr 0)
        (.of_forall fun _ => Real.exp_nonneg _), integral_exp_mul_Ioi hr]
      simp

/-! ### Steps between consecutive points of a strip -/

open scoped Classical in
/-- The distance between `p` and `q` if both lie in $[0, 1) \times [s/m, (s+1)/m)$ and the first
coordinate of `p` is smaller than that of `q`, and `0` otherwise. -/
private noncomputable def stepWeight (m s : ℕ) (p q : ℝ × ℝ) : ℝ≥0∞ :=
  if (p.1 ∈ Ico 0 1 ∧ p.2 ∈ Ico (s / m : ℝ) ((s + 1) / m)) ∧
      (q.1 ∈ Ico 0 1 ∧ p.1 < q.1) ∧ q.2 ∈ Ico (s / m : ℝ) ((s + 1) / m) then
    ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
  else 0

private lemma measurable_stepWeight (m s : ℕ) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => stepWeight m s q.1 q.2 := by
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact ((measurable_fst.fst measurableSet_Ico).inter (measurable_fst.snd measurableSet_Ico)).inter
    (((measurable_snd.fst measurableSet_Ico).inter
      (measurableSet_lt measurable_fst.fst measurable_snd.fst)).inter
      (measurable_snd.snd measurableSet_Ico))

open scoped Classical in
/-- The `stepWeight` of `z i` and `z j` if no `z k` with second coordinate in $[s/m, (s+1)/m)$ has
its first coordinate strictly between those of `z i` and `z j`, and `0` otherwise. -/
private noncomputable def stepTerm {n : ℕ} (m s : ℕ) (i j : Fin n) (z : Fin n → ℝ × ℝ) : ℝ≥0∞ :=
  if ∀ k, z k ∉ cell m s (z i).1 (z j).1 then stepWeight m s (z i) (z j) else 0

private lemma measurable_stepTerm {n : ℕ} (m s : ℕ) (i j : Fin n) :
    Measurable (stepTerm m s i j) := by
  have hq : Measurable fun z : Fin n → ℝ × ℝ => (z i, z j) := by fun_prop
  exact Measurable.ite (measurableSet_avoid measurable_pi_apply (measurable_pi_apply i).fst
    (measurable_pi_apply j).fst) ((measurable_stepWeight m s).comp hq) measurable_const

private lemma lintegral_stepTerm_le {m s N : ℕ} (hs : s < m) (i j : Fin (N + 2)) :
    ∫⁻ z, stepTerm m s i j z ∂Measure.pi (fun _ : Fin (N + 2) => squareLaw) ≤
      ∫⁻ p, ∫⁻ q, stepWeight m s p q * ENNReal.ofReal (Real.exp (-(N * ((q.1 - p.1) / m))))
        ∂squareLaw ∂squareLaw := by
  by_cases hij : j = i
  · subst hij
    simp [stepTerm, stepWeight]
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hij
  classical
  let Φ (p q : ℝ × ℝ) (r : Fin N → ℝ × ℝ) : ℝ≥0∞ :=
    if ∀ k, r k ∉ cell m s p.1 q.1 then stepWeight m s p q else 0
  have hΦ : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) × (Fin N → ℝ × ℝ) => Φ q.1 q.2.1 q.2.2 :=
    Measurable.ite (measurableSet_avoid
      (z := fun q : (ℝ × ℝ) × (ℝ × ℝ) × (Fin N → ℝ × ℝ) => q.2.2)
      (fun k => (measurable_pi_apply k).comp measurable_snd.snd) measurable_fst.fst
      measurable_snd.fst.fst)
      ((measurable_stepWeight m s).comp (measurable_fst.prodMk measurable_snd.fst))
      measurable_const
  refine (lintegral_mono fun z => ?_).trans ((lintegral_two_coords squareLaw i j hΦ).trans_le
    (lintegral_mono fun p => lintegral_mono fun q => ?_))
  · by_cases h : ∀ k, z k ∉ cell m s (z i).1 (z (i.succAbove j)).1
    · simp only [stepTerm, Φ, h, not_false_eq_true, implies_true, ite_true, le_refl]
    · rw [stepTerm, ite_eq_right h]
      exact zero_le
  · by_cases h : stepWeight m s p q = 0
    · simp [Φ, h]
    · have h' := not_not.1 (mt (fun h' => ite_eq_right h') h)
      have he : Φ p q =
          {r | ∀ k, r k ∉ cell m s p.1 q.1}.indicator fun _ => stepWeight m s p q := by
        ext r
        simp only [Φ, indicator, mem_ofPred_eq]
      rw [he, lintegral_indicator (measurableSet_avoid measurable_pi_apply measurable_const
        measurable_const), setLIntegral_const]
      exact mul_le_mul_right (pi_avoid_cell_le hs h'.1.1.1 h'.2.1.2.le h'.2.1.1.2.le N) _

/-- The integral of $\sqrt{t^2 + d^2}\, E(t)$ over $0 < t < 1$. -/
private noncomputable def rowIntegral (E : ℝ → ℝ≥0∞) (d : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 1, ENNReal.ofReal √(t ^ 2 + d ^ 2) * E t

private lemma measurable_rowIntegral {E : ℝ → ℝ≥0∞} (hE : Measurable E) :
    Measurable (rowIntegral E) :=
  Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ =>
    ENNReal.ofReal √(q.2 ^ 2 + q.1 ^ 2) * E q.2)
    (Measurable.mul (by fun_prop) (hE.comp measurable_snd))

private lemma lintegral_stepWeight_le (m s : ℕ) {E : ℝ → ℝ≥0∞} (hE : Measurable E) :
    ∫⁻ p, ∫⁻ q, stepWeight m s p q * E (q.1 - p.1) ∂squareLaw ∂squareLaw ≤
      ∫⁻ y in Ico (s / m : ℝ) ((s + 1) / m), ∫⁻ y' in Ico (s / m : ℝ) ((s + 1) / m),
        rowIntegral E |y' - y| := by
  let I := Ico (s / m : ℝ) ((s + 1) / m)
  have hle : squareLaw ≤ (volume : Measure ℝ).prod volume :=
    squareLaw_eq_restrict.trans_le Measure.restrict_le_self
  have hin (p : ℝ × ℝ) : ∫⁻ q, stepWeight m s p q * E (q.1 - p.1) ∂squareLaw ≤
      (Ico 0 1).indicator (fun _ => 1) p.1 *
        I.indicator (fun y => ∫⁻ y' in I, rowIntegral E |y' - y|) p.2 := by
    have hm : Measurable fun q : ℝ × ℝ => stepWeight m s p q * E (q.1 - p.1) :=
      ((measurable_stepWeight m s).comp measurable_prodMk_left).mul
        (hE.comp (measurable_fst.sub_const _))
    refine (lintegral_mono' hle le_rfl).trans ?_
    rw [lintegral_prod_symm _ hm.aemeasurable]
    by_cases hp : p.1 ∈ Ico 0 1 ∧ p.2 ∈ I
    · rw [indicator_of_mem hp.1, indicator_of_mem hp.2, one_mul,
        ← lintegral_indicator measurableSet_Ico]
      refine lintegral_mono fun y' => ?_
      by_cases hy : y' ∈ I
      · rw [indicator_of_mem hy, ← lintegral_add_left_eq_self _ p.1]
        refine (lintegral_mono fun t => ?_).trans_eq (lintegral_indicator measurableSet_Ioo _)
        by_cases ht : p.1 + t ∈ Ico 0 1 ∧ p.1 < p.1 + t
        · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1.2, hp.1.1]⟩
          rw [indicator_of_mem ht', stepWeight, ite_eq_left ⟨hp, ht, hy⟩, sq_abs]
          simp only [sub_add_cancel_left, add_sub_cancel_left, neg_sq]
          rw [← neg_sub y' p.2, neg_sq]
        · rw [stepWeight, ite_eq_right fun h => ht h.2.1, zero_mul]
          exact zero_le
      · refine (lintegral_congr fun x' => ?_).trans_le (lintegral_zero.trans_le zero_le)
        rw [stepWeight, ite_eq_right fun h => hy h.2.2, zero_mul]
    · refine (lintegral_congr fun y' => (lintegral_congr fun x' => ?_).trans
        lintegral_zero).trans_le (lintegral_zero.trans_le zero_le)
      rw [stepWeight, ite_eq_right fun h => hp h.1, zero_mul]
  have hΘ : Measurable fun y => ∫⁻ y' in I, rowIntegral E |y' - y| :=
    Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => rowIntegral E |q.2 - q.1|)
      ((measurable_rowIntegral hE).comp (by fun_prop))
  refine (lintegral_mono hin).trans ((lintegral_mono' hle le_rfl).trans_eq ?_)
  rw [lintegral_prod_mul (measurable_const.indicator measurableSet_Ico).aemeasurable
    (hΘ.indicator measurableSet_Ico).aemeasurable, lintegral_indicator measurableSet_Ico,
    lintegral_indicator measurableSet_Ico]
  simp [I]

private lemma lintegral_abs (g : ℝ → ℝ≥0∞) : ∫⁻ t, g |t| = 2 * ∫⁻ t in Ioi 0, g t := by
  have h1 : ∫⁻ t in Ioi (0 : ℝ), g |t| = ∫⁻ t in Ioi 0, g t :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [abs_of_pos ht]
  have h2 : ∫⁻ t in Iic (0 : ℝ), g |t| = ∫⁻ t in Ioi (0 : ℝ), g |t| := by
    rw [← restrict_Iio_eq_restrict_Iic,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding]
    simp
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi, h2, h1, two_mul]

private lemma lintegral_interval_sub_le {c h : ℝ} {Γ : ℝ → ℝ≥0∞} (hΓ : Measurable Γ) :
    ∫⁻ y in Ico c (c + h), ∫⁻ y' in Ico c (c + h), Γ |y' - y| ≤
      2 * ∫⁻ d in Ioi 0, Γ d * ENNReal.ofReal (h - d) := by
  let I := Ico c (c + h)
  let K : Set (ℝ × ℝ) := {q | q.1 ∈ I ∧ q.1 + q.2 ∈ I}
  have hK (y d : ℝ) : (y, d) ∈ K ↔ y ∈ I ∧ y + d ∈ I := Iff.rfl
  calc
    _ = ∫⁻ y, ∫⁻ d, K.indicator (fun q => Γ |q.2|) (y, d) := by
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ I
      · rw [indicator_of_mem hy, ← lintegral_indicator measurableSet_Ico,
          ← lintegral_add_left_eq_self _ y]
        refine lintegral_congr fun d => ?_
        simp only [indicator, add_sub_cancel_left, hK, hy, true_and, I]
      · rw [indicator_of_notMem hy]
        simp [indicator, hK, hy]
    _ = ∫⁻ d, ∫⁻ y, K.indicator (fun q => Γ |q.2|) (y, d) := by
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact (hΓ.comp (continuous_abs.measurable.comp measurable_snd)).indicator
        ((measurable_fst measurableSet_Ico).inter
          ((measurable_fst.add measurable_snd) measurableSet_Ico))
    _ ≤ ∫⁻ d, Γ |d| * ENNReal.ofReal (h - |d|) := by
      refine lintegral_mono fun d => ?_
      have he (y : ℝ) : K.indicator (fun q => Γ |q.2|) (y, d) ≤
          (Ico (c + max 0 (-d)) (c + h - max 0 d)).indicator (fun _ => Γ |d|) y := by
        by_cases hy : y ∈ I ∧ y + d ∈ I
        · have hm : y ∈ Ico (c + max 0 (-d)) (c + h - max 0 d) := by
            obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
            constructor
            · rcases max_cases 0 (-d) with h | h <;> linarith [h.1]
            · rcases max_cases 0 d with h | h <;> linarith [h.1]
          rw [indicator_of_mem ((hK y d).2 hy), indicator_of_mem hm]
        · rw [indicator_of_notMem (mt (hK y d).1 hy)]
          exact zero_le
      refine (lintegral_mono he).trans_eq ?_
      rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
      congr 2
      rcases le_total 0 d with hd | hd <;> simp [hd, abs_of_nonneg, abs_of_nonpos]
      ring
    _ = _ := lintegral_abs fun d => Γ d * ENNReal.ofReal (h - d)

private lemma lintegral_scale {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi 0, f t = ENNReal.ofReal c * ∫⁻ a in Ioi 0, f (c * a) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ProbabilityTheory.lintegral_comp_mul_left_of_pos hc]
  refine congrArg _ (lintegral_congr fun a => ?_)
  simp only [indicator, mem_Ioi, mul_pos_iff_of_pos_left hc]

private lemma lintegral_scaled_strip {c : ℝ} (hc : 0 < c) :
    2 * ∫⁻ d in Ioi 0, (∫⁻ t in Ioi 0, ENNReal.ofReal (√(t ^ 2 + d ^ 2) *
        Real.exp (-(3 * (t / c))))) * ENNReal.ofReal (c - d) =
      ENNReal.ofReal (c ^ 4) * ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioo (0 : ℝ) 1, stripWeight a d := by
  have hin (d : ℝ) (hd : d ∈ Ioi (0 : ℝ)) :
      (∫⁻ t in Ioi 0, ENNReal.ofReal (√(t ^ 2 + (c * d) ^ 2) *
        Real.exp (-(3 * (t / c))))) * ENNReal.ofReal (c - c * d) = ENNReal.ofReal (c ^ 3 / 2) *
        (Iio 1).indicator (fun d => ∫⁻ a in Ioi (0 : ℝ), stripWeight a d) d := by
    by_cases h1 : d < 1
    · have hr (a : ℝ) : √((c * a) ^ 2 + (c * d) ^ 2) * Real.exp (-(3 * (c * a / c))) =
          c * (Real.exp (-(3 * a)) * √(a ^ 2 + d ^ 2)) := by
        rw [show (c * a) ^ 2 + (c * d) ^ 2 = c ^ 2 * (a ^ 2 + d ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_cancel_left₀ _ hc.ne']
        ring
      have h2 : 0 < 1 - d := by linarith
      simp only [indicator_of_mem (mem_Iio.2 h1), stripWeight]
      rw [lintegral_scale hc]
      simp_rw [hr, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (1 - d))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc, mul_right_comm,
        ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
    · rw [indicator_of_notMem (by simpa using h1), mul_zero, ENNReal.ofReal_of_nonpos, mul_zero]
      nlinarith [not_lt.1 h1]
  have hm : Measurable fun p : ℝ × ℝ => stripWeight p.2 p.1 := by unfold stripWeight; fun_prop
  rw [lintegral_scale hc, setLIntegral_congr_fun measurableSet_Ioi hin,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi,
    lintegral_lintegral_swap hm.aemeasurable, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma lintegral_step_le {m s N : ℕ} (hm : 0 < m) (hN : N + 2 = 3 * m ^ 2) :
    ∫⁻ p, ∫⁻ q, stepWeight m s p q * ENNReal.ofReal (Real.exp (-(N * ((q.1 - p.1) / m))))
        ∂squareLaw ∂squareLaw ≤
      ENNReal.ofReal (Real.exp (2 / m) * (1 / m) ^ 4 * (1772791 / 10 ^ 7)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let E (t : ℝ) := ENNReal.ofReal (Real.exp (-(N * (t / m))))
  let Γ (d : ℝ) := ∫⁻ t in Ioi 0,
    ENNReal.ofReal (√(t ^ 2 + d ^ 2) * Real.exp (-(3 * (t / (1 / m)))))
  have hE : Measurable E := by fun_prop
  have hN' : (N : ℝ) + 2 = 3 * m ^ 2 := by exact_mod_cast hN
  have hle (d : ℝ) : rowIntegral E d ≤ ENNReal.ofReal (Real.exp (2 / m)) * Γ d := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_).trans
      (lintegral_mono_set Ioo_subset_Ioi_self)
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      mul_left_comm, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (Real.sqrt_nonneg _))
    have h1 : (N : ℝ) * (t / m) = 3 * (t / (1 / m)) - 2 / m * t := by
      rw [eq_sub_of_add_eq hN']
      field_simp
    have h2 : 2 / m * t ≤ 2 / m * 1 := mul_le_mul_of_nonneg_left ht.2.le (by positivity)
    linarith
  calc
    _ ≤ 2 * ∫⁻ d in Ioi 0, rowIntegral E d * ENNReal.ofReal (1 / m - d) :=
      (lintegral_stepWeight_le m s hE).trans
        (add_div (s : ℝ) 1 m ▸ lintegral_interval_sub_le (measurable_rowIntegral hE))
    _ ≤ 2 * ∫⁻ d in Ioi 0, ENNReal.ofReal (Real.exp (2 / m)) *
        (Γ d * ENNReal.ofReal (1 / m - d)) := by
      refine mul_le_mul' le_rfl (lintegral_mono fun d => ?_)
      rw [← mul_assoc]
      exact mul_le_mul' (hle d) le_rfl
    _ = ENNReal.ofReal (Real.exp (2 / m)) * (ENNReal.ofReal ((1 / m) ^ 4) *
        ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioo (0 : ℝ) 1, stripWeight a d) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_scaled_strip (one_div_pos.2 hm'), mul_left_comm]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl lintegral_stripWeight_le)

/-! ### The expected length of a shortest tour -/

private lemma mem_strip_iff {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : 0 ≤ y) (s : ℕ) :
    y ∈ Ico (s / m : ℝ) ((s + 1) / m) ↔ ⌊m * y⌋₊ = s := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Nat.floor_eq_iff (by positivity), mem_Ico, div_le_iff₀' hm', lt_div_iff₀' hm']

private lemma ofReal_stepSum_le {m n : ℕ} (hm : 0 < m) (s : ℕ) {z : Fin n → ℝ × ℝ}
    (hz : ∀ k, (z k).1 ∈ Ico (0 : ℝ) 1 ∧ (z k).2 ∈ Ico (0 : ℝ) 1) :
    ENNReal.ofReal (stepSum (fun k => planePoint (z k)) (fun k => (z k).1)
      {k | ⌊m * (z k).2⌋₊ = s}) ≤ ∑ i, ∑ j, stepTerm m s i j z := by
  classical
  have hst (k : Fin n) := mem_strip_iff hm (hz k).2.1 s
  unfold stepSum
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs <;> positivity]
  refine (Finset.sum_le_sum fun i hi => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by split_ifs <;> positivity]
  refine (Finset.sum_le_sum fun j hj => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hi' := (hst i).2 (Finset.mem_filter.1 hi).2
  have hj' := (hst j).2 (Finset.mem_filter.1 hj).2
  split_ifs with h
  · rw [stepTerm, ite_eq_left, stepWeight, ite_eq_left ⟨⟨(hz i).1, hi'⟩, ⟨(hz j).1, h.1⟩, hj'⟩,
      dist_planePoint]
    exact fun k hk => h.2 k (by simpa using (hst k).1 hk.2) hk.1
  · simp

private lemma ofReal_tour_le {M n : ℕ} (hM : 0 < M) {z : Fin n → ℝ × ℝ}
    (hz : ∀ k, (z k).1 ∈ Ico (0 : ℝ) 1 ∧ (z k).2 ∈ Ico (0 : ℝ) 1)
    (hx : Function.Injective fun k => (z k).1) :
    ENNReal.ofReal (shortestTourLength fun k => planePoint (z k)) ≤
      ∑ s ∈ Finset.range (2 * M), (gap (2 * M) s (fun _ => 0) id z +
        gap (2 * M) s (fun t => 1 - t) (fun _ => 1) z +
          ∑ i, ∑ j, stepTerm (2 * M) s i j z) + 5 := by
  have hm : 0 < 2 * M := by omega
  have hm' : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast hm
  have hst (k : Fin n) (s : ℕ) := mem_strip_iff hm (hz k).2.1 s
  obtain ⟨g, g', hg, hg1, hle⟩ := exists_strip_tour hM z (fun k => Ico_subset_Icc_self (hz k).1)
    hx (fun k => ⌊((2 * M : ℕ) : ℝ) * (z k).2⌋₊)
    (fun k => (Nat.floor_lt (mul_nonneg hm'.le (hz k).2.1)).2 (by nlinarith [(hz k).2.2]))
    (fun k => by
      have h := (hst k _).2 rfl
      rw [mem_Ico, add_div] at h
      rw [abs_le]
      constructor <;> linarith [h.1, h.2, (by positivity : (0 : ℝ) ≤ 1 / (2 * M : ℕ))])
  refine (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_add_le.trans ?_)
  refine add_le_add ((Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
    (fun _ _ => ENNReal.ofReal_add_le) _ _).trans (Finset.sum_le_sum fun s _ => ?_)) (by simp)
  refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add
    (ofReal_le_gap (hg1 s).1 fun k t ht hk => ?_) (ofReal_le_gap (hg1 s).2 fun k t ht hk => ?_)))
    (ofReal_stepSum_le hm s hz))
  all_goals
    have h := hg k
    rw [(hst k s).1 hk.2] at h
  · exact (h.1.trans_lt hk.1.2).not_gt ht.2
  · linarith [hk.1.1, ht.2, h.2]

private lemma lintegral_tour_le {M N : ℕ} (hM : 0 < M) (hN : N + 2 = 3 * (2 * M) ^ 2) :
    ∫⁻ z, ENNReal.ofReal (shortestTourLength fun k => planePoint (z k))
        ∂Measure.pi (fun _ : Fin (N + 2) => squareLaw) ≤
      ENNReal.ofReal (9 * (2 * M : ℕ) * Real.exp (2 / (2 * M : ℕ)) * (1772791 / 10 ^ 7) + 6) := by
  have hm : 0 < 2 * M := by omega
  obtain ⟨m, hmdef⟩ : ∃ m, m = 2 * M := ⟨_, rfl⟩
  rw [← hmdef] at hN hm ⊢
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN' : ((N + 2 : ℕ) : ℝ) = 3 * m ^ 2 := by exact_mod_cast hN
  let b := Real.exp (2 / m) * (1 / m) ^ 4 * (1772791 / 10 ^ 7)
  have hT (s : ℕ) (i j : Fin (N + 2)) := measurable_stepTerm m s i j
  have h1 (s : ℕ) : Measurable (gap (n := N + 2) m s (fun _ => 0) id) :=
    measurable_measure_prodMk_left (measurableSet_gap _ m s measurable_const measurable_id)
  have h2 (s : ℕ) : Measurable (gap (n := N + 2) m s (fun t => 1 - t) (fun _ => 1)) :=
    measurable_measure_prodMk_left (measurableSet_gap _ m s
      (measurable_const.sub measurable_id) measurable_const)
  calc
    _ ≤ ∫⁻ z, (∑ s ∈ Finset.range m, (gap m s (fun _ => 0) id z +
        gap m s (fun t => 1 - t) (fun _ => 1) z + ∑ i, ∑ j, stepTerm m s i j z) + 5)
        ∂Measure.pi (fun _ : Fin (N + 2) => squareLaw) := by
      refine lintegral_mono_ae ((ae_mem_square_and_injective N).mono fun z hz => ?_)
      rw [hmdef]
      exact ofReal_tour_le hM hz.1 hz.2
    _ ≤ ∑ _s ∈ Finset.range m, (ENNReal.ofReal (m / (N + 2 : ℕ)) +
        ENNReal.ofReal (m / (N + 2 : ℕ)) +
          ∑ _i : Fin (N + 2), ∑ _j : Fin (N + 2), ENNReal.ofReal b) + 5 := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_finsetSum _ fun s _ => by fun_prop]
      refine add_le_add (Finset.sum_le_sum fun s hs => ?_) le_rfl
      have hs := Finset.mem_range.1 hs
      rw [lintegral_add_left (by fun_prop), lintegral_add_left (h1 s),
        lintegral_finsetSum _ fun i _ => by fun_prop]
      refine add_le_add (add_le_add (lintegral_gap_le hs (by omega) measurable_const measurable_id
        fun t ht => ⟨le_rfl, ht.2.le, sub_zero t⟩) (lintegral_gap_le hs (by omega)
        (measurable_const.sub measurable_id) measurable_const fun t ht =>
          ⟨sub_nonneg.2 ht.2.le, le_rfl, sub_sub_cancel 1 t⟩)) (Finset.sum_le_sum fun i _ => ?_)
      rw [lintegral_finsetSum _ fun j _ => hT s i j]
      exact Finset.sum_le_sum fun j _ => (lintegral_stepTerm_le hs i j).trans
        (lintegral_step_le hm hN)
    _ = ENNReal.ofReal (9 * m * Real.exp (2 / m) * (1772791 / 10 ^ 7) + (2 / 3 + 5)) := by
      have hb : 0 ≤ b := by positivity
      simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_natCast (N + 2),
        show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hm'.le,
        ← ENNReal.ofReal_add (by positivity) (by norm_num), hN']
      congr 1
      dsimp only [b]
      field_simp
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

private lemma lintegral_normalized_le {M N : ℕ} (hM : 0 < M) (hN : N + 2 = 3 * (2 * M) ^ 2) :
    ∫⁻ ω, ENNReal.ofReal (normalizedTourLength planeRealization.points ω (N + 2))
        ∂Measure.infinitePi (fun _ => squareLaw) ≤
      ENNReal.ofReal (3 * √3 * Real.exp (2 / (2 * M : ℕ)) * (1772791 / 10 ^ 7) +
        6 / √3 / (2 * M : ℕ)) := by
  have hm : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast (by omega : 0 < 2 * M)
  have hsq : √((N + 2 : ℕ) : ℝ) = √3 * (2 * M : ℕ) := by
    rw [hN, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hm.le]
    norm_num
  calc
    _ = ∫⁻ ω : ℕ → ℝ × ℝ, ENNReal.ofReal (1 / (√3 * (2 * M : ℕ))) * ENNReal.ofReal
        (shortestTourLength fun k : Fin (N + 2) => planePoint (ω k))
        ∂Measure.infinitePi (fun _ => squareLaw) := by
      refine lintegral_congr fun ω => ?_
      rw [normalized_eq (Nat.succ_pos _), hsq, ← ENNReal.ofReal_mul (by positivity), one_div,
        ← div_eq_inv_mul]
    _ = ENNReal.ofReal (1 / (√3 * (2 * M : ℕ))) * ∫⁻ z, ENNReal.ofReal
        (shortestTourLength fun k => planePoint (z k))
        ∂Measure.pi (fun _ : Fin (N + 2) => squareLaw) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← (measurePreserving_prefix (N + 2)).lintegral_comp (measurable_tour _)]
    _ ≤ _ := by
      refine (mul_le_mul' le_rfl (lintegral_tour_le hM hN)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
      ring

/-! ### The upper bound -/

/-- **Statement of Steinerberger's upper bound.** The proposition that the
Beardwood–Halton–Hammersley constant $\beta_2$ satisfies
$\beta_2 \le 0.92117 - \frac{9}{16} \cdot 10^{-6}$. -/
def steinerberger2015ImprovedUpperBound : Prop :=
  β₂ ≤ (92117 : ℝ) / 100000 - (9 : ℝ) / 16 * (1 / 1000000)

/-- **Steinerberger's upper bound for the BHH constant.** The Beardwood–Halton–Hammersley constant
$\beta_2$ satisfies $\beta_2 \le 0.92117 - \frac{9}{16} \cdot 10^{-6}$.

Source: Steinerberger, New Bounds for the Traveling Salesman Constant (2015). -/
theorem steinerberger2015ImprovedUpperBound_holds :
    steinerberger2015ImprovedUpperBound := by
  let P := Measure.infinitePi fun _ : ℕ => squareLaw
  let N (t : ℕ) := 3 * (2 * (t + 1)) ^ 2 - 2
  have hN (t : ℕ) : N t + 2 = 3 * (2 * (t + 1)) ^ 2 :=
    Nat.sub_add_cancel (by nlinarith [Nat.zero_le t])
  have hNt : Tendsto (fun t => N t + 2) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) tendsto_id
    rw [hN, id]
    nlinarith
  let f (t : ℕ) (ω : ℕ → ℝ × ℝ) :=
    ENNReal.ofReal (normalizedTourLength planeRealization.points ω (N t + 2))
  have hf (t : ℕ) : Measurable (f t) := by
    have h := ((measurable_tour (N t + 2)).comp (measurePreserving_prefix _).measurable).const_mul
      (ENNReal.ofReal (√(N t + 2 : ℕ))⁻¹)
    convert h using 2 with ω
    simp only [f, normalized_eq (Nat.succ_pos _), Function.comp_apply]
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
  have hlim : ∀ᵐ ω ∂P, liminf (fun t => f t ω) atTop = ENNReal.ofReal β₂ := by
    have h : HasBHHLimit _ _ _ β₂ := unitSquareBHHTheorem_holds.1.2 planeRealization
    filter_upwards [h] with ω hω
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.comp hNt)).liminf_eq
  let F (t : ℕ) := 3 * √3 * Real.exp (2 / (2 * (t + 1) : ℕ)) * (1772791 / 10 ^ 7) +
    6 / √3 / (2 * (t + 1) : ℕ)
  have hF : Tendsto F atTop (𝓝 (3 * √3 * (1772791 / 10 ^ 7))) := by
    have hk : Tendsto (fun t : ℕ => ((2 * (t + 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
        (fun t => by dsimp only [id]; omega) tendsto_id)
    have h0 (c : ℝ) : Tendsto (fun t : ℕ => c / ((2 * (t + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hk
    simpa only [Real.exp_zero, mul_one, add_zero] using!
      ((((Real.continuous_exp.tendsto 0).comp (h0 2)).const_mul (3 * √3)).mul_const
        (1772791 / 10 ^ 7)).add (h0 (6 / √3))
  have hle : ENNReal.ofReal β₂ ≤ ENNReal.ofReal (3 * √3 * (1772791 / 10 ^ 7)) := by
    calc
      _ = ∫⁻ ω, liminf (fun t => f t ω) atTop ∂P := by
        rw [lintegral_congr_ae hlim, lintegral_const, measure_univ, mul_one]
      _ ≤ liminf (fun t => ∫⁻ ω, f t ω ∂P) atTop := lintegral_liminf_le hf
      _ ≤ liminf (fun t => ENNReal.ofReal (F t)) atTop :=
        liminf_le_liminf (.of_forall fun t => lintegral_normalized_le t.succ_pos (hN t))
      _ = _ := ((ENNReal.continuous_ofReal.tendsto _).comp hF).liminf_eq
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  have h3 : √3 ≤ 17320509 / 10 ^ 7 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  unfold steinerberger2015ImprovedUpperBound
  linarith

end MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted
