/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ExplicitFormula
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ZetaBasics
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.DensitySieve
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ZeroFreeRegion
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry1Powersum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The zero sum for the triangle weight

For `n ≥ 1316`, with `x = n ^ 155` and `δ = 155 log (1 + 1 / n) / 2`, the sum of
`m(ρ) ‖smoothKernel x δ 1 ρ‖` over the zeros `ρ` of `ζ` with positive real part, counted with
their orders `m(ρ)`, is at most `x (e ^ δ - 1) ^ 2 / 2` (`zero_sum_bound`).
-/

noncomputable section

namespace MetaMathlibExt

open Real MeasureTheory Finset

private def cutoff (a : ℝ) := 465 / 196 * log a
private def width (a : ℝ) := 155 * log (1 + 1 / a) / 2
private def mainTerm (a : ℝ) := a ^ 155 * (exp (width a) - 1) ^ 2
private def contribution (a : ℝ) (z : ℂ) := zetaOrder z * ‖smoothKernel (a ^ 155) (width a) 1 z‖

private lemma zero_window (t : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ |z.im - t| ≤ 1 / 2) :
    ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) ≤ 15 * log (|t| + 2) + 50 :=
  zeta_zero_count_window t S hS

open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry1Powersum

private lemma zero_free_high {z : ℂ} (hz : riemannZeta z = 0) (ht : 2 < |z.im|) :
    1 / 6 ≤ max 17 (log |z.im|) * (1 - z.re) :=
  zero_free_capped (fun _ hw hwt => re_lt_of_riemannZeta_eq_zero_of_abs_im_le_two hw hwt) hz ht

private lemma cutoff_lower {a : ℝ} (ha : 1316 ≤ a) : 17 ≤ cutoff a := by
  have h₁ : exp (17 / 200) ≤ 200 / 183 := by
    have h := add_one_le_exp (-(17 / 200))
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
    linarith
  have h₂ : exp (717 / 100) ≤ a := by
    calc
      _ = exp 1 ^ 7 * exp (17 / 200) ^ 2 := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
        norm_num
      _ ≤ (2.719 : ℝ) ^ 7 * (200 / 183) ^ 2 := by gcongr; linarith [exp_one_lt_d9]
      _ ≤ 1316 := by norm_num
      _ ≤ a := ha
  have hl := log_le_log (exp_pos _) h₂
  rw [log_exp] at hl
  unfold cutoff
  linarith

private lemma width_bounds {a : ℝ} (ha : 1316 ≤ a) :
    0 < width a ∧ exp (width a) + 1 ≤ a / 36 * (exp (width a) - 1) := by
  have ha0 : 0 < a := by linarith
  have hpos : 0 < width a := by
    have h := log_pos (by linarith [one_div_pos.mpr ha0] : 1 < 1 + 1 / a)
    unfold width
    positivity
  have hlow : 75 / a ≤ width a := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < (1 + 1 / a)⁻¹)
    rw [log_inv] at h
    have h' : 75 / a ≤ 155 * (1 - (1 + 1 / a)⁻¹) / 2 := by
      field_simp
      linarith
    unfold width
    linarith
  have hhigh : width a ≤ 3 / 50 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / a)
    have h' : 1 / a ≤ 1 / 1316 := one_div_le_one_div_of_le (by norm_num) ha
    unfold width
    linarith
  have he : exp (width a) ≤ 50 / 47 := by
    have h := add_one_le_exp (-(width a))
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
    linarith only [h, mul_le_mul_of_nonneg_right hhigh (exp_pos (width a)).le]
  refine ⟨hpos, ?_⟩
  calc
    _ ≤ 75 / 36 := by linarith
    _ = a / 36 * (75 / a) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (width a)]) (by positivity)

private lemma kernel_near {a : ℝ} (ha : 1316 ≤ a) {z : ℂ} (hz : z ∈ positiveReZetaZeros) :
    ‖smoothKernel (a ^ 155) (width a) 1 z‖ ≤
      exp (-(196 / 3) * (cutoff a * (1 - z.re))) * mainTerm a := by
  have ha0 : 0 < a := by linarith
  have hδ := (width_bounds ha).1
  have hβ : z.re ≤ 1 := le_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz.1
  have hE : ‖PerronKernel.E1 (z * width a)‖ ≤ (exp (width a) - 1) / width a := by
    unfold PerronKernel.E1
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun t => exp (width a * t)) zero_le_one ?_ ?_) ?_
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.re_mul_ofReal, exp_le_exp]
      simpa only [one_mul, mul_comm (width a) t] using
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβ hδ.le) ht.1.le
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    · rw [PerronKernel.integral_exp_mul hδ.ne', mul_one, mul_zero, exp_zero]
  have hpow : ((a ^ 155 : ℝ) ^ z.re) = exp (-(196 / 3) * (cutoff a * (1 - z.re))) * a ^ 155 := by
    rw [Real.rpow_def_of_pos (by positivity), log_pow, ← exp_log (by positivity : 0 < a ^ 155),
      ← exp_add, log_pow]
    unfold cutoff
    push_cast
    congr 1
    ring
  rw [smoothKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hpow,
    splineTransform, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le,
    mainTerm, ← mul_assoc (exp _) (a ^ 155)]
  have hm := mul_le_mul_of_nonneg_left hE hδ.le
  rw [mul_div_cancel₀ _ hδ.ne'] at hm
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) (by positivity)

private lemma kernel_far {a : ℝ} (ha : 1316 ≤ a) {z : ℂ} (hz : z ∈ positiveReZetaZeros)
    (ht : 0 < |z.im|) :
    ‖smoothKernel (a ^ 155) (width a) 1 z‖ ≤
      1 / |z.im| ^ 2 * ((a / 36) ^ 2 * mainTerm a) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hβ : z.re ≤ 1 := le_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz.1
  obtain ⟨hδ, hratio⟩ := width_bounds ha
  refine (norm_smoothKernel_le_of_mem_strip (by positivity) hδ 1 hz.2 hβ).trans ?_
  have hpow : (a ^ 155 : ℝ) ^ z.re ≤ a ^ 155 := by
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ ha1) hβ).trans (by simp)
  have hk := (min_le_right (width a * exp (width a)) ((exp (width a) + 1) / ‖z‖)).trans
    ((div_le_div_of_nonneg_left (by positivity) ht (Complex.abs_im_le_norm z)).trans
      (div_le_div_of_nonneg_right hratio ht.le))
  refine (mul_le_mul hpow (pow_le_pow_left₀ (by positivity) hk 2) (by positivity)
    (by positivity)).trans ?_
  unfold mainTerm
  rw [div_pow, mul_pow]
  exact le_of_eq (by ring)

private lemma count_interval {L : ℝ} (hL : 17 ≤ L) (S : Finset ℂ) (u v : ℝ) (huv : u ≤ v)
    (hS : ∀ z ∈ S, z ∈ positiveReZetaZeros ∧ u ≤ z.im ∧ z.im ≤ v ∧ |z.im| ≤ 2 * exp L) :
    ∑ z ∈ S, zetaOrder z ≤ (v - u + 1) * (20 * L) := by
  have hL0 : 0 < L := by linarith
  let I := Finset.range (⌊v - u⌋₊ + 1)
  let j := fun z : ℂ => ⌊z.im - u⌋₊
  have hj (z : ℂ) (hz : z ∈ S) : j z ∈ I := mem_range.mpr
    (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(hS z hz).2.2.1] : z.im - u ≤ v - u)))
  have hcard : (I.card : ℝ) ≤ v - u + 1 := by
    unfold I
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (sub_nonneg.mpr huv)) _
  rw [← Finset.sum_fiberwise_of_maps_to (g := j) hj zetaOrder]
  calc
    _ ≤ ∑ _ ∈ I, 20 * L := by
      refine Finset.sum_le_sum fun i _ => ?_
      let F := S.filter fun z => j z = i
      let t := u + i + 1 / 2
      have hw (z : ℂ) (hz : z ∈ F) : |z.im - t| ≤ 1 / 2 := by
        obtain ⟨hz', hzj⟩ := mem_filter.mp hz
        have hl := Nat.floor_le (sub_nonneg.mpr (hS z hz').2.1)
        have hu := Nat.lt_floor_add_one (z.im - u)
        unfold j at hzj
        rw [hzj] at hl hu
        unfold t
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      change ∑ z ∈ F, zetaOrder z ≤ _
      rcases F.eq_empty_or_nonempty with h | ⟨z, hz⟩
      · rw [h, sum_empty]; positivity
      have hF (w : ℂ) (hw' : w ∈ F) : riemannZeta w = 0 ∧ 0 < w.re ∧ |w.im - t| ≤ 1 / 2 := by
        have hz' := (hS w (mem_filter.mp hw').1).1
        exact ⟨hz'.1, hz'.2, hw w hw'⟩
      refine (zero_window t F hF).trans ?_
      have hu := (hS z (mem_filter.mp hz).1).2.2.2
      have htr := abs_sub_abs_le_abs_sub t z.im
      rw [abs_sub_comm] at htr
      have ht : |t| + 2 ≤ 4 * exp L := by linarith [hw z hz, add_one_le_exp L]
      have hlog := log_le_log (by positivity) ht
      rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hlog
      have h4 : log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
        norm_num
        linarith [log_two_lt_d9]
      linarith
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

private lemma density_all {L : ℝ} (hL : 17 ≤ L) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ positiveReZetaZeros ∧ |z.im| ≤ exp L) (v : ℝ) :
    ∑ z ∈ S with L * (1 - z.re) < v, zetaOrder z ≤ 1100 * exp (16 * v) := by
  rcases lt_or_ge v (9 / 100 * L) with hv | hv
  · apply zero_density_sieve hL hv
    intro z hz
    obtain ⟨hz', h⟩ := mem_filter.mp hz
    exact ⟨(hS z hz').1.1, (hS z hz').2, h⟩
  have hL0 : 0 < L := by linarith
  have hcnt := count_interval hL S (-exp L) (exp L) (by linarith [exp_pos L]) (by
    intro z hz
    obtain ⟨h₁, h₂⟩ := hS z hz
    exact ⟨h₁, (abs_le.mp h₂).1, (abs_le.mp h₂).2, by linarith [exp_pos L]⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun z _ _ => zetaOrder_nonneg z)).trans (hcnt.trans ?_)
  calc
    _ ≤ 3 * exp L * (20 * L) := by
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp L]) (by positivity)
    _ = 60 * L * exp L := by ring
    _ ≤ 1100 * exp (16 * v - L) * exp L :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (16 * v - L)]) (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add, sub_add_cancel]

private lemma zero_distance {L : ℝ} (hL : 17 ≤ L) {z : ℂ} (hz : z ∈ positiveReZetaZeros)
    (ht : |z.im| ≤ exp L) : 1 / 6 ≤ L * (1 - z.re) := by
  rcases le_or_gt |z.im| 2 with h | h
  · have hβ := re_lt_of_riemannZeta_eq_zero_of_abs_im_le_two hz.1 h
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hβ.le)]
  · have h₁ : z.re ≤ 1 := le_of_not_ge fun hu => riemannZeta_ne_zero_of_one_le_re hu hz.1
    have h₂ := log_le_log (by linarith) ht
    rw [log_exp] at h₂
    exact (zero_free_high hz.1 h).trans (mul_le_mul_of_nonneg_right (max_le hL h₂)
      (sub_nonneg.mpr h₁))

private lemma exp_density_margin : 3650 ≤ exp (148 / 3 * (1 / 6)) := by
  calc
    _ ≤ (2.718 : ℝ) ^ 8 * (10 / 9 : ℝ) ^ 2 := by norm_num
    _ ≤ exp 1 ^ 8 * exp (1 / 9) ^ 2 := by
      have h₁ : 2.718 ≤ exp 1 := by linarith [exp_one_gt_d9]
      have h₂ : 10 / 9 ≤ exp (1 / 9) := by linarith [add_one_le_exp (1 / 9)]
      gcongr
    _ = _ := by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; norm_num

private lemma density_integral (S : Finset ℂ) (d : ℂ → ℝ)
    (hd : ∀ z ∈ S, 1 / 6 ≤ d z)
    (hc : ∀ v : ℝ, ∑ z ∈ S with d z < v, zetaOrder z ≤ 1100 * exp (16 * v)) :
    ∑ z ∈ S, zetaOrder z * exp (-(196 / 3) * d z) ≤ 2 / 5 := by
  let f (z : ℂ) := (Set.Ioi (d z)).indicator
    (fun v : ℝ => (zetaOrder z * (196 / 3)) * exp (-(196 / 3) * v))
  have hi (z : ℂ) (_ : z ∈ S) : IntegrableOn (f z) (Set.Ioi (1 / 6)) := by
    exact ((integrableOn_exp_mul_Ioi (by norm_num : -(196 / 3 : ℝ) < 0) (1 / 6)).const_mul
      (zetaOrder z * (196 / 3))).indicator measurableSet_Ioi
  have he (z : ℂ) (hz : z ∈ S) :
      zetaOrder z * exp (-(196 / 3) * d z) = ∫ v in Set.Ioi (1 / 6), f z v := by
    unfold f
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi (hd z hz)),
      integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(196 / 3 : ℝ) < 0)]
    ring
  have hbound (v : ℝ) (_ : v ∈ Set.Ioi (1 / 6 : ℝ)) :
      ∑ z ∈ S, f z v ≤ (1100 * (196 / 3)) * exp (-(148 / 3) * v) := by
    calc
      _ = (∑ z ∈ S with d z < v, zetaOrder z) * ((196 / 3) * exp (-(196 / 3) * v)) := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp [f, Set.indicator, mul_assoc]
      _ ≤ 1100 * exp (16 * v) * ((196 / 3) * exp (-(196 / 3) * v)) :=
        mul_le_mul_of_nonneg_right (hc v) (by positivity)
      _ = _ := by
        rw [mul_mul_mul_comm, ← exp_add, show 16 * v + -(196 / 3) * v = -(148 / 3) * v by ring]
  calc
    _ = ∫ v in Set.Ioi (1 / 6), ∑ z ∈ S, f z v := by
      rw [integral_finsetSum S hi]
      exact Finset.sum_congr rfl he
    _ ≤ ∫ v in Set.Ioi (1 / 6 : ℝ), (1100 * (196 / 3)) * exp (-(148 / 3) * v) := by
      exact setIntegral_mono_on (integrable_finsetSum S hi)
        ((integrableOn_exp_mul_Ioi (by norm_num : -(148 / 3 : ℝ) < 0) _).const_mul _)
        measurableSet_Ioi hbound
    _ ≤ 2 / 5 := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(148 / 3 : ℝ) < 0),
        neg_mul, exp_neg]
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3650) exp_density_margin
      rw [one_div] at h
      linarith

private lemma near_sum {a : ℝ} (ha : 1316 ≤ a) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ positiveReZetaZeros ∧ |z.im| ≤ exp (cutoff a)) :
    ∑ z ∈ S, contribution a z ≤ 2 / 5 * mainTerm a := by
  have hL := cutoff_lower ha
  have hm : 0 ≤ mainTerm a := by
    have : 0 < a := by linarith
    unfold mainTerm
    positivity
  have h := density_integral S (fun z => cutoff a * (1 - z.re))
    (fun z hz => zero_distance hL (hS z hz).1 (hS z hz).2) (density_all hL S hS)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hm)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel_near ha (hS z hz).1) (zetaOrder_nonneg z)

private lemma count_shell {L : ℝ} (hL : 17 ≤ L) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ positiveReZetaZeros ∧ exp L ≤ |z.im| ∧ |z.im| ≤ 2 * exp L) :
    ∑ z ∈ S, zetaOrder z ≤ 41 * L * exp L := by
  have hL0 : 0 < L := by linarith
  have he : 40 ≤ exp L := by
    calc
      _ ≤ (2.7 : ℝ) ^ 4 := by norm_num
      _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ ≤ _ := by rw [← exp_nat_mul]; exact exp_le_exp.mpr (by norm_num; linarith)
  have hpos := count_interval hL (S.filter fun z => 0 ≤ z.im) (exp L) (2 * exp L)
    (by linarith) (by
      intro z hz
      obtain ⟨hz', hz0⟩ := mem_filter.mp hz
      obtain ⟨hzs, hmin, hmax⟩ := hS z hz'
      refine ⟨hzs, ?_, (abs_le.mp hmax).2, hmax⟩
      rwa [abs_of_nonneg hz0] at hmin)
  have hneg := count_interval hL (S.filter fun z => ¬0 ≤ z.im) (-(2 * exp L)) (-exp L)
    (by linarith) (by
      intro z hz
      obtain ⟨hz', hz0⟩ := mem_filter.mp hz
      obtain ⟨hzs, hmin, hmax⟩ := hS z hz'
      refine ⟨hzs, (abs_le.mp hmax).1, ?_, hmax⟩
      rw [abs_of_neg (not_le.mp hz0)] at hmin
      linarith)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z : ℂ => 0 ≤ z.im)]
  refine (add_le_add hpos hneg).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he hL0.le]

private lemma shell_reciprocal {L : ℝ} (hL : 17 ≤ L) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ positiveReZetaZeros ∧ exp L ≤ |z.im| ∧ |z.im| ≤ 2 * exp L) :
    ∑ z ∈ S, zetaOrder z * (1 / |z.im| ^ 2) ≤ 41 * L / exp L := by
  calc
    _ ≤ ∑ z ∈ S, zetaOrder z * (1 / exp L ^ 2) := by
      refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (zetaOrder_nonneg z)
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (exp_pos _).le (hS z hz).2.1 2)
    _ ≤ 41 * L * exp L * (1 / exp L ^ 2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (count_shell hL S hS) (by positivity)
    _ = _ := by field_simp

private lemma dyadic_tail (N : ℕ) {L : ℝ} (hL : 17 ≤ L) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ positiveReZetaZeros ∧ exp L ≤ |z.im|)
    (hN : ∀ z ∈ S, |z.im| < exp L * 2 ^ N) :
    ∑ z ∈ S, zetaOrder z * (1 / |z.im| ^ 2) ≤ 90 * L / exp L := by
  have hL0 : 0 < L := by linarith
  induction N generalizing S L with
  | zero =>
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
      have h := hN z hz
      rw [pow_zero, mul_one] at h
      exact h.not_ge (hS z hz).2
    rw [he, Finset.sum_empty]
    positivity
  | succ N ih =>
    have hL' : 17 ≤ L + log 2 := by linarith [log_two_gt_d9]
    have hdouble : exp (L + log 2) = 2 * exp L := by rw [exp_add, exp_log (by norm_num), mul_comm]
    let P (z : ℂ) := |z.im| ≤ 2 * exp L
    have hlo := shell_reciprocal hL (S.filter P) (by
      intro z hz
      obtain ⟨hz', hzP⟩ := mem_filter.mp hz
      exact ⟨(hS z hz').1, (hS z hz').2, hzP⟩)
    have hhi := ih (L := L + log 2) hL' (S.filter fun z => ¬P z) (by
      intro z hz
      obtain ⟨hz', hzP⟩ := mem_filter.mp hz
      rw [hdouble]
      exact ⟨(hS z hz').1, (not_le.mp hzP).le⟩) (by
        intro z hz
        rw [hdouble, show 2 * exp L * 2 ^ N = exp L * 2 ^ (N + 1) by ring]
        exact hN z (mem_filter.mp hz).1) (by linarith)
    rw [hdouble] at hhi
    rw [← Finset.sum_filter_add_sum_filter_not S P]
    refine (add_le_add hlo hhi).trans ?_
    field_simp
    linarith [log_two_lt_d9]

private lemma reciprocal_tail {L : ℝ} (hL : 17 ≤ L) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ positiveReZetaZeros ∧ exp L ≤ |z.im|) :
    ∑ z ∈ S, zetaOrder z * (1 / |z.im| ^ 2) ≤ 90 * L / exp L := by
  have hL0 : 0 < L := by linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ z ∈ S, |z.im|) (by norm_num : (1 : ℝ) < 2)
  refine dyadic_tail N hL S hS (fun z hz => ?_)
  have hle : |z.im| ≤ ∑ w ∈ S, |w.im| :=
    Finset.single_le_sum (f := fun w : ℂ => |w.im|) (fun w _ => abs_nonneg _) hz
  exact lt_of_le_of_lt hle
    (hN.trans_le (le_mul_of_one_le_left (by positivity) (one_le_exp hL0.le)))

private lemma tail_numeric {a : ℝ} (ha : 1316 ≤ a) :
    90 * cutoff a / exp (cutoff a) * (a / 36) ^ 2 ≤ 1 / 10 := by
  have ha0 : 0 < a := by linarith
  have hL := cutoff_lower ha
  have hpow : 12 ≤ exp (5 / 2) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [← exp_nat_mul, show (↑(2 : ℕ) : ℝ) * (5 / 2) = ↑(5 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact (show (12 : ℝ) ^ 2 ≤ 2.71 ^ 5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have ht : 7 / 10 * cutoff a ≤ exp (cutoff a - 2 * log a) := by
    have h' : 3 / 20 * cutoff a ≤ cutoff a - 2 * log a := by
      unfold cutoff
      linarith [log_nonneg (show 1 ≤ a by linarith)]
    refine le_trans ?_ (exp_le_exp.mpr h')
    calc
      _ ≤ 12 * (3 / 20 * cutoff a - 5 / 2 + 1) := by linarith
      _ ≤ exp (5 / 2) * exp (3 / 20 * cutoff a - 5 / 2) :=
        mul_le_mul hpow (add_one_le_exp _) (by linarith) (exp_pos _).le
      _ = _ := by rw [← exp_add, add_sub_cancel]
  have he : exp (2 * log a) = a ^ 2 := by rw [two_mul, exp_add, exp_log ha0, sq]
  rw [exp_sub, he, le_div_iff₀ (by positivity)] at ht
  field_simp
  nlinarith only [ht, exp_pos (cutoff a)]

private lemma far_sum {a : ℝ} (ha : 1316 ≤ a) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ positiveReZetaZeros ∧ exp (cutoff a) ≤ |z.im|) :
    ∑ z ∈ S, contribution a z ≤ 1 / 10 * mainTerm a := by
  have ha0 : 0 < a := by linarith
  have hm : 0 ≤ mainTerm a := by unfold mainTerm; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tail_numeric ha) hm)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (reciprocal_tail (cutoff_lower ha) S hS)
    (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel_far ha (hS z hz).1
    ((exp_pos _).trans_le (hS z hz).2)) (zetaOrder_nonneg z)

private lemma finite_zero_sum {a : ℝ} (ha : 1316 ≤ a) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ positiveReZetaZeros) :
    ∑ z ∈ S, contribution a z ≤ 1 / 2 * mainTerm a := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z : ℂ => |z.im| ≤ exp (cutoff a))]
  have hn := near_sum ha (S.filter fun z => |z.im| ≤ exp (cutoff a)) (fun z hz =>
    ⟨hS z (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩)
  have hf := far_sum ha (S.filter fun z => ¬|z.im| ≤ exp (cutoff a)) (fun z hz =>
    ⟨hS z (mem_filter.mp hz).1, (not_le.mp (mem_filter.mp hz).2).le⟩)
  exact (add_le_add hn hf).trans (by linarith)

/-- For $n ≥ 1316$, the sum of the absolute values of the triangular kernel at the
positive-real-part zeta zeros, counted with multiplicity, is at most half its value at one.
Here the base is $n^{155}$ and the step is $155\log(1+1/n)/2$. -/
public theorem zero_sum_bound {n : ℕ} (hn : 1316 ≤ n) :
    ∑' ρ : positiveReZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
      ‖smoothKernel ((n : ℝ) ^ 155) (155 * Real.log (1 + 1 / (n : ℝ)) / 2) 1 ρ‖ ≤
      1 / 2 * ((n : ℝ) ^ 155 * (Real.exp (155 * Real.log (1 + 1 / (n : ℝ)) / 2) - 1) ^ 2) := by
  classical
  apply tsum_le_of_sum_le' (by positivity)
  intro s
  have h := finite_zero_sum (a := n) (by exact_mod_cast hn)
    (s.image (fun ρ : positiveReZetaZeros => (ρ : ℂ))) (by
      intro z hz
      obtain ⟨ρ, _, rfl⟩ := mem_image.mp hz
      exact ρ.property)
  rw [Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)] at h
  exact h

end MetaMathlibExt
