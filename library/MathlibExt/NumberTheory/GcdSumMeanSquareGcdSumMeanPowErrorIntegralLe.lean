/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.ArithmeticFunction.GcdSumMeanSquare
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Deriv
import MathlibExt.Analysis.Complex.TaylorRemainder
import MathlibExt.Analysis.Complex.RectilinearCycle
import MathlibExt.NumberTheory.ArithmeticFunction.GcdSumMeanPow
import MathlibExt.NumberTheory.LSeries.AbelContinuation
import MathlibExt.NumberTheory.LSeries.InvRiemannZeta

/-!
# Integral of the error term for moments of the gcd-sum function

Source: Isao Kiuchi and Yuki Tsuruta, *Mean Square Estimates for GCD-Sum Functions*,
INTEGERS 25 (2025), Article A53, Corollary 1.

The theorem `MetaMathlibExt.gcdSumMean_pow_error_integral_le` bounds the integrated error
under the Riemann hypothesis. Mellin inversion expresses the integrated sum on a vertical
line. Shifting the line gives the polynomial main term from the pole at one.
-/

namespace MetaMathlibExt

open Complex Filter MeasureTheory Polynomial Set
open scoped Interval Nat Topology

private noncomputable def verticalPoint (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I

@[simp] private lemma verticalPoint_re (σ t : ℝ) : (verticalPoint σ t).re = σ := by
  simp [verticalPoint]

@[simp] private lemma verticalPoint_im (σ t : ℝ) : (verticalPoint σ t).im = t := by
  simp [verticalPoint]

private lemma continuous_verticalPoint (σ : ℝ) : Continuous (verticalPoint σ) := by
  unfold verticalPoint
  fun_prop

private lemma integrable_of_vertical_bound {f : ℝ → ℂ} (hf : Continuous f) {p C T : ℝ}
    (hp : p < -1) (h : ∀ t, T ≤ |t| → ‖f t‖ ≤ C * |t| ^ p) : Integrable f := by
  set R := max T 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hr : Integrable (fun t : ℝ => ((1 + ‖t‖ ^ 2) : ℝ) ^ (p / 2)) := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < -p := by simpa using (neg_lt_neg hp)
    simpa only [neg_neg] using integrable_rpow_neg_one_add_norm_sq hdim
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hf.continuousOn
  set D := max (max C 0 * (2 : ℝ) ^ (-(p / 2))) (max B 0 * (1 + R ^ 2) ^ (-(p / 2)))
  refine (hr.const_mul D).mono' hf.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  change ‖f t‖ ≤ D * (1 + ‖t‖ ^ 2) ^ (p / 2)
  rw [Real.norm_eq_abs]
  have hpos : 0 < 1 + |t| ^ 2 := by positivity
  have he : (1 + |t| ^ 2) ^ (p / 2) = ((1 + |t| ^ 2) ^ (-(p / 2)))⁻¹ := by
    rw [← Real.rpow_neg hpos.le, neg_neg]
  rw [he, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
  by_cases ht : |t| ≤ R
  · refine le_trans ?_ (le_max_right _ _)
    gcongr
    · exact (hB t (abs_le.mp ht)).trans (le_max_left _ _)
    · linarith
  · have htR : R ≤ |t| := le_of_not_ge ht
    have ht1 : 1 ≤ |t| := (le_max_right _ _).trans htR
    have hb : 1 + |t| ^ 2 ≤ 2 * |t| ^ 2 := by nlinarith
    refine le_trans ?_ (le_max_left _ _)
    calc
      ‖f t‖ * (1 + |t| ^ 2) ^ (-(p / 2)) ≤
          max C 0 * |t| ^ p * (2 * |t| ^ 2) ^ (-(p / 2)) := by
        gcongr
        · exact (h t ((le_max_left _ _).trans htR)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · linarith
      _ = max C 0 * 2 ^ (-(p / 2)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
        norm_num
        rw [show -(2 * (p / 2)) = -p by ring]
        rw [mul_mul_mul_comm, ← Real.rpow_add (zero_lt_one.trans_le ht1), add_neg_cancel,
          Real.rpow_zero, mul_one]

private lemma kernel_integrable {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t => (verticalPoint σ t * (verticalPoint σ t + 1))⁻¹) := by
  have hn (t : ℝ) : verticalPoint σ t * (verticalPoint σ t + 1) ≠ 0 := by
    apply mul_ne_zero
    · intro h
      have := congrArg re h
      simp at this
      linarith
    · intro h
      have := congrArg re h
      simp at this
      linarith
  refine integrable_of_vertical_bound ((continuous_verticalPoint σ).mul
    ((continuous_verticalPoint σ).add continuous_const) |>.inv₀ hn)
    (p := -2) (C := 1) (T := 1) (by norm_num) ?_
  intro t ht
  rw [norm_inv, norm_mul, one_mul, Real.rpow_neg (abs_nonneg t)]
  rw [Real.rpow_two]
  apply inv_anti₀ (by positivity)
  have h₁ := abs_im_le_norm (verticalPoint σ t)
  have h₂ := abs_im_le_norm (verticalPoint σ t + 1)
  simp at h₁ h₂
  rw [sq]
  gcongr

-- The integrated summatory function uses the Mellin transform of the ramp.
private noncomputable def ramp (x : ℝ) : ℂ := (max (1 - x) 0 : ℝ)

private lemma mellin_ramp {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent ramp s ∧ mellin ramp s = (s * (s + 1))⁻¹ := by
  have hpow {z : ℂ} (hz : -1 < z.re) :
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ z) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_cpow_iff (by norm_num)).2 hz
  have h₀ : -1 < (s - 1).re := by simp; linarith
  have h₁ : -1 < s.re := by linarith
  have heq : EqOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • ramp x)
      ((Ioo 0 1).indicator (fun x : ℝ => (x : ℂ) ^ (s - 1) - (x : ℂ) ^ s)) (Ioi 0) := by
    intro x hx
    change (x : ℂ) ^ (s - 1) • ramp x =
      (Ioo (0 : ℝ) 1).indicator (fun y : ℝ => (y : ℂ) ^ (s - 1) - (y : ℂ) ^ s) x
    by_cases hx1 : x < 1
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨hx, hx1⟩), ramp, max_eq_left (by linarith)]
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
      push_cast
      have hmul : (x : ℂ) ^ (s - 1) * x = (x : ℂ) ^ s := by
        calc
          (x : ℂ) ^ (s - 1) * x = (x : ℂ) ^ (s - 1) * (x : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
          _ = (x : ℂ) ^ s := by rw [← cpow_add _ _ hx0, sub_add_cancel]
      rw [smul_eq_mul, mul_sub, mul_one, hmul]
    · have hxn : x ∉ Ioo (0 : ℝ) 1 := fun h => hx1 h.2
      rw [indicator_of_notMem hxn, ramp, max_eq_right (by linarith)]
      simp
  constructor
  · refine ((integrable_indicator_iff measurableSet_Ioo).2
        ((hpow h₀).sub (hpow h₁))).integrableOn.congr_fun ?_ measurableSet_Ioi
    exact heq.symm
  · unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self, integral_sub (hpow h₀) (hpow h₁),
      setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl h₀), integral_cpow (Or.inl h₁)]
    have hs0 : s ≠ 0 := by
      intro h
      simp [h] at hs
    have hs1 : s + 1 ≠ 0 := by
      intro h
      have := congrArg re h
      simp at this
      linarith
    simp [zero_cpow hs0, zero_cpow hs1]
    field_simp
    ring

private lemma mellinInv_kernel {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    mellinInv σ (fun s : ℂ => (s * (s + 1))⁻¹) x = ramp x := by
  have heq (t : ℝ) :
      mellin ramp (verticalPoint σ t) = (verticalPoint σ t * (verticalPoint σ t + 1))⁻¹ :=
    (mellin_ramp (by simpa using hσ)).2
  have hF : VerticalIntegrable (mellin ramp) σ := by
    change Integrable (fun t => mellin ramp (verticalPoint σ t))
    simp_rw [heq]
    exact kernel_integrable hσ
  have h := mellinInv_mellin_eq σ ramp hx (mellin_ramp (by simpa using hσ)).1 hF
    (by unfold ramp; fun_prop)
  change (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, (x : ℂ) ^ (-verticalPoint σ t) •
    mellin ramp (verticalPoint σ t)) = ramp x at h
  simp_rw [heq] at h
  exact h

private lemma integral_summatory (a : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    (∫ u in (1 : ℝ)..T, ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) =
      ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (T - n : ℝ) • a n := by
  let S := Finset.Icc 1 ⌊T⌋₊
  have hpoint : EqOn (fun u : ℝ => ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n)
      (fun u => ∑ n ∈ S, (Ici (n : ℝ)).indicator (fun _ => a n) u) (uIcc 1 T) := by
    intro u hu
    rw [uIcc_of_le hT] at hu
    have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ S :=
      Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hu.2)
    symm
    trans ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (Ici (n : ℝ)).indicator (fun _ => a n) u
    · symm
      apply Finset.sum_subset hsub
      intro n hn hnu
      apply indicator_of_notMem
      intro h
      exact hnu (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
        (Nat.le_floor_iff (zero_le_one.trans hu.1)).2 h⟩)
    · apply Finset.sum_congr rfl
      intro n hn
      exact indicator_of_mem (Nat.floor_le (zero_le_one.trans hu.1) |>.trans'
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2)) _
  have hi (n : ℕ) :
      IntervalIntegrable ((Ici (n : ℝ)).indicator (fun _ => a n)) volume 1 T := by
    rw [intervalIntegrable_iff]
    have hconst : IntegrableOn (fun _ : ℝ => a n) (uIcc 1 T) volume :=
      ContinuousOn.integrableOn_compact isCompact_uIcc continuousOn_const
    exact (hconst.indicator measurableSet_Ici).mono_set uIoc_subset_uIcc
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_finsetSum fun n _ => hi n]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hnT : (n : ℝ) ≤ T := (Nat.le_floor_iff (zero_le_one.trans hT)).1 (Finset.mem_Icc.mp hn).2
  rw [intervalIntegral.integral_of_le hT, setIntegral_indicator measurableSet_Ici]
  have hs : Ioc (1 : ℝ) T ∩ Ici (n : ℝ) = Ici (n : ℝ) ∩ Ioc (1 : ℝ) T := inter_comm _ _
  rw [hs]
  have hev : Ici (n : ℝ) ∩ Ioc (1 : ℝ) T =ᵐ[volume] Ioc (n : ℝ) T := by
    filter_upwards [Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := (n : ℝ))] with u hu
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_Ici] at hu ⊢
    constructor
    · exact fun h => ⟨hu.mpr h.1, h.2.2⟩
    · exact fun h => ⟨hu.mp h.1, hn1.trans_lt h.1, h.2⟩
  rw [setIntegral_congr_set hev, ← intervalIntegral.integral_of_le hnT,
    intervalIntegral.integral_const]

private lemma perron_integrated (a : ℕ → ℂ) {σ T : ℝ} (hσ : 0 < σ) (hT : 1 ≤ T)
    (ha : LSeriesSummable a (σ : ℂ)) :
    (∫ u in (1 : ℝ)..T, ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        (T : ℂ) ^ (verticalPoint σ t + 1) *
          (LSeries a (verticalPoint σ t) / (verticalPoint σ t * (verticalPoint σ t + 1))) := by
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let z := verticalPoint σ
  let K := fun t => (z t * (z t + 1))⁻¹
  let F := fun (n : ℕ) (t : ℝ) =>
    (T : ℂ) ^ (z t) * LSeries.term a (z t) n * K t
  have hnorm (n : ℕ) (t : ℝ) :
      ‖F n t‖ = T ^ σ * ‖LSeries.term a (σ : ℂ) n‖ * ‖K t‖ := by
    simp [F, z, LSeries.norm_term_eq, norm_cpow_eq_rpow_re_of_pos hT₀]
  have hFm (n : ℕ) : Continuous (F n) := by
    have hz : Continuous z := continuous_verticalPoint σ
    have hK : Continuous K := by
      refine (hz.mul (hz.add continuous_const)).inv₀ fun t => mul_ne_zero ?_ ?_
      · intro h
        have := congrArg re h
        simp [z] at this
        linarith
      · intro h
        have := congrArg re h
        simp [z] at this
        linarith
    have hpow (x : ℝ) (hx : 0 < x) : Continuous (fun t => (x : ℂ) ^ (z t)) := by
      exact hz.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    by_cases hn : n = 0
    · simpa [F, hn] using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
    · have hn₀ : (n : ℝ) > 0 := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hden : ∀ t, (n : ℂ) ^ z t ≠ 0 := fun _ => cpow_ne_zero_iff.mpr
        (Or.inl (Nat.cast_ne_zero.mpr hn))
      simpa only [F, LSeries.term_def, ite_eq_right hn, ← ofReal_natCast] using
        (show Continuous (fun t => (T : ℂ) ^ z t * (a n / (n : ℂ) ^ z t) * K t) from
          ((hpow T hT₀).mul (continuous_const.div (hpow n hn₀)
            (fun t => by simpa only [ofReal_natCast] using hden t))).mul hK)
  have hKn : Integrable (fun t => ‖K t‖) := (kernel_integrable hσ).norm
  have hiF (n : ℕ) : Integrable (F n) :=
    (hKn.const_mul (T ^ σ * ‖LSeries.term a (σ : ℂ) n‖)).mono'
      (hFm n).aestronglyMeasurable (ae_of_all _ fun t => (hnorm n t).le)
  have hsum : Summable (fun n => ∫ t : ℝ, ‖F n t‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact (((summable_norm_iff.mpr ha).mul_left _).mul_right _)
  have hscale (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
      F n t = a n * (((n : ℝ) / T : ℝ) : ℂ) ^ (-z t) * K t := by
    dsimp only [F]
    rw [LSeries.term_def, ite_eq_right hn]
    have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    rw [ofReal_div, div_cpow_ofReal_nonneg hn₀ hT₀.le, ofReal_natCast, cpow_neg, cpow_neg,
      div_inv_eq_mul, div_eq_mul_inv]
    ring
  have hinv (n : ℕ) (hn : n ≠ 0) :
      (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, F n t) = a n * ramp ((n : ℝ) / T) := by
    have hn₀ : 0 < (n : ℝ) / T := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hT₀
    rw [show (∫ t : ℝ, F n t) = a n *
        (∫ t : ℝ, (((n : ℝ) / T : ℝ) : ℂ) ^ (-z t) * K t) by
          simp_rw [hscale n hn, mul_assoc, integral_const_mul] ]
    rw [← mul_smul_comm]
    congr 1
    simpa [mellinInv, z, K, verticalPoint, smul_eq_mul] using mellinInv_kernel hσ hn₀
  have hsummation : (∫ t : ℝ, (T : ℂ) ^ (z t) * (LSeries a (z t) / (z t * (z t + 1)))) =
      ∑' n, ∫ t : ℝ, F n t := by
    rw [integral_tsum_of_summable_integral_norm hiF hsum]
    congr 1
    ext t
    simp only [F, LSeries, div_eq_mul_inv, K, tsum_mul_right, tsum_mul_left, mul_assoc]
  have hTne : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT₀.ne'
  have hrepr : (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ,
      (T : ℂ) ^ (z t + 1) * (LSeries a (z t) / (z t * (z t + 1)))) =
      ∑' n, T • ((1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, F n t) := by
    have heq (t : ℝ) : (T : ℂ) ^ (z t + 1) * (LSeries a (z t) / (z t * (z t + 1))) =
        T • ((T : ℂ) ^ (z t) * (LSeries a (z t) / (z t * (z t + 1)))) := by
      rw [cpow_add _ _ hTne, cpow_one, Complex.real_smul]
      ring
    simp_rw [heq, integral_smul, hsummation, smul_comm (1 / (2 * Real.pi) : ℝ) T,
      ← tsum_const_smul'']
  rw [integral_summatory a hT, hrepr, tsum_eq_sum (s := Finset.Icc 1 ⌊T⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    have hn₀ : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    have hnT := (Nat.le_floor_iff hT₀.le).1 (Finset.mem_Icc.mp hn).2
    rw [hinv n hn₀, ramp, max_eq_left (by rw [sub_nonneg, div_le_one hT₀]; exact hnT)]
    push_cast
    simp only [Complex.real_smul, ofReal_sub, ofReal_natCast]
    field_simp
  · intro n hn
    by_cases hn₀ : n = 0
    · simp [F, hn₀]
    · have hnT : T < n := by
        by_contra! hc
        exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn₀, (Nat.le_floor_iff hT₀.le).2 hc⟩)
      have hramp : 1 - (n : ℝ) / T ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hT₀, one_mul]
        exact hnT.le
      rw [hinv n hn₀, ramp, max_eq_right hramp]
      simp

-- Taylor expansion at one reduces the boundary integral to the simple Cauchy kernel.
open RectilinearRectangle in
private lemma boundary_repeated_pole {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h1 : 1 ∈ U)
    (hG : AnalyticOnNhd ℂ G U) (m : ℕ) {a b Y : ℝ}
    (ha : a < 1) (hb : 1 < b) (hY : 0 < Y)
    (hR : (ofBounds a b (-Y) Y).carrier ⊆ U) :
    (ofBounds a b (-Y) Y).boundaryIntegral (fun s => G s / (s - 1) ^ (m + 1)) =
      2 * (Real.pi : ℂ) * I * (iteratedDeriv m G 1 / m !) := by
  let B (f : ℂ → ℂ) := (ofBounds a b (-Y) Y).boundaryIntegral f
  let W := U \ ({1} : Set ℂ)
  have hmem (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc (-Y) Y)
      (hne : x ≠ 1 ∨ y ≠ 0) : verticalPoint x y ∈ W := by
    refine ⟨hR ?_, ?_⟩
    · simpa [carrier, Complex.Rectangle, Complex.mem_reProdIm] using And.intro hx hy
    · intro h
      have h' := mem_singleton_iff.mp h
      have hr : x = 1 := by simpa only [verticalPoint_re, one_re] using congrArg re h'
      have hi : y = 0 := by simpa only [verticalPoint_im, one_im] using congrArg im h'
      exact hne.elim (fun h => h hr) (fun h => h hi)
  have hhor (f : ℂ → ℂ) (hf : ContinuousOn f W) (y : ℝ)
      (hy : y = -Y ∨ y = Y) :
      IntervalIntegrable (fun x => f (verticalPoint x y)) volume a b := by
    refine (hf.comp (by unfold verticalPoint; fun_prop) ?_).intervalIntegrable
    intro x hx
    have hyn : y ≠ 0 := by rcases hy with rfl | rfl <;> linarith
    exact hmem x y hx (hy.elim (· ▸ left_mem_uIcc) (· ▸ right_mem_uIcc)) (Or.inr hyn)
  have hver (f : ℂ → ℂ) (hf : ContinuousOn f W) (x : ℝ)
      (hx : x = a ∨ x = b) :
      IntervalIntegrable (fun y => f (verticalPoint x y)) volume (-Y) Y := by
    refine (hf.comp (continuous_verticalPoint x).continuousOn ?_).intervalIntegrable
    intro y hy
    have hxn : x ≠ 1 := by rcases hx with rfl | rfl <;> linarith
    exact hmem x y (hx.elim (· ▸ left_mem_uIcc) (· ▸ right_mem_uIcc)) hy (Or.inl hxn)
  have hcongr {f g : ℂ → ℂ} (h : EqOn f g W) : B f = B g := by
    unfold B
    simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
      ofBounds_second_re, ofBounds_second_im]
    change (∫ x in a..b, f (verticalPoint x (-Y))) - (∫ x in a..b, f (verticalPoint x Y)) +
      I • (∫ y in (-Y)..Y, f (verticalPoint b y)) - I • (∫ y in (-Y)..Y, f (verticalPoint a y)) =
      _
    rw [intervalIntegral.integral_congr (fun x hx => h (hmem x (-Y) hx left_mem_uIcc
      (Or.inr (by linarith)))),
      intervalIntegral.integral_congr (fun x hx => h (hmem x Y hx right_mem_uIcc
        (Or.inr hY.ne'))),
      intervalIntegral.integral_congr (fun y hy => h (hmem b y right_mem_uIcc hy
        (Or.inl (by linarith)))),
      intervalIntegral.integral_congr (fun y hy => h (hmem a y left_mem_uIcc hy (Or.inl ha.ne)))]
    rfl
  have hadd {f g : ℂ → ℂ} (hf : ContinuousOn f W) (hg : ContinuousOn g W) :
      B (fun s => f s + g s) = B f + B g := by
    simp only [B, boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
      ofBounds_second_re, ofBounds_second_im]
    simp only [← verticalPoint.eq_def, intervalIntegral.integral_add (hhor _ hf _ (Or.inl rfl))
      (hhor _ hg _ (Or.inl rfl)), intervalIntegral.integral_add (hhor _ hf _ (Or.inr rfl))
      (hhor _ hg _ (Or.inr rfl)), intervalIntegral.integral_add (hver _ hf _ (Or.inl rfl))
      (hver _ hg _ (Or.inl rfl)), intervalIntegral.integral_add (hver _ hf _ (Or.inr rfl))
      (hver _ hg _ (Or.inr rfl)), smul_add]
    abel
  have hmul (c : ℂ) (f : ℂ → ℂ) : B (fun s => c * f s) = c * B f := by
    simp only [B, boundaryIntegral, intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  have hpower (j : ℤ) : ContinuousOn (fun s : ℂ => (s - 1) ^ j) W :=
    fun s hs => (((continuous_id.sub continuous_const).continuousAt.zpow₀
      j (Or.inl (sub_ne_zero.mpr (show s ≠ 1 from hs.2)))).continuousWithinAt)
  have hzero (j : ℤ) (hj : j ≠ -1) : B (fun s : ℂ => (s - 1) ^ j) = 0 := by
    let g := fun s : ℂ => (s - 1) ^ (j + 1) / (j + 1 : ℤ)
    have hd (s : ℂ) (hs : s ∈ W) : HasDerivAt g ((s - 1) ^ j) s := by
      have hn : (↑(j + 1) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hh := (hasDerivAt_zpow (j + 1) (s - 1)
        (Or.inl (sub_ne_zero.mpr hs.2))).comp s ((hasDerivAt_id s).sub_const 1)
      have h := hh.div_const (↑(j + 1) : ℂ)
      rwa [add_sub_cancel_right, mul_one, mul_comm (↑(j + 1) : ℂ),
        mul_div_cancel_right₀ _ hn] at h
    have hh (y : ℝ) (hy : y = -Y ∨ y = Y) :
        (∫ x in a..b, (verticalPoint x y - 1) ^ j) =
          g (verticalPoint b y) - g (verticalPoint a y) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => g (verticalPoint x y)) (fun x hx => ?_) (hhor _ (hpower j) _ hy)
      have hz : verticalPoint x y ∈ W := hmem x y hx
        (hy.elim (· ▸ left_mem_uIcc) (· ▸ right_mem_uIcc))
        (Or.inr (by rcases hy with rfl | rfl <;> linarith))
      exact ((hd _ hz).comp_add_const (x : ℂ) ((y : ℂ) * I)).comp_ofReal
    have hv (x : ℝ) (hx : x = a ∨ x = b) :
        I * (∫ y in (-Y)..Y, (verticalPoint x y - 1) ^ j) =
          g (verticalPoint x Y) - g (verticalPoint x (-Y)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => g (verticalPoint x y)) (fun y hy => ?_)
        ((hver _ (hpower j) _ hx).const_mul I)
      have hz : verticalPoint x y ∈ W := hmem x y
        (hx.elim (· ▸ left_mem_uIcc) (· ▸ right_mem_uIcc)) hy
        (Or.inl (by rcases hx with rfl | rfl <;> linarith))
      have hlin : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
      simpa [verticalPoint, mul_comm] using ((hd _ hz).comp (y : ℂ) hlin).comp_ofReal
    simp only [B, boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
      ofBounds_second_re, ofBounds_second_im, smul_eq_mul, ← verticalPoint.eq_def]
    rw [hh _ (Or.inl rfl), hh _ (Or.inr rfl), hv _ (Or.inr rfl), hv _ (Or.inl rfl)]
    ring
  obtain ⟨g, hg, hexp, -⟩ := exists_taylor_remainder_circleIntegral hU h1 hG (m + 1)
  let c := fun j : ℕ => iteratedDeriv j G 1 / (Nat.factorial j : ℂ)
  let f := fun j : ℕ => fun s : ℂ => c j * (s - 1) ^ ((j : ℤ) - (m + 1 : ℕ))
  have hf (j : ℕ) : ContinuousOn (f j) W := continuousOn_const.mul (hpower _)
  have hsum (S : Finset ℕ) : B (fun s => ∑ j ∈ S, f j s) = ∑ j ∈ S, B (f j) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [B, boundaryIntegral]
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      rw [hadd (hf _) (continuousOn_finsetSum _ fun j _ => hf j), ih]
  have heq : EqOn (fun s => G s / (s - 1) ^ (m + 1))
      (fun s => (∑ j ∈ Finset.range (m + 1), f j s) + g s) W := by
    intro s hs
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2
    dsimp only
    rw [hexp s hs.1, add_div, Finset.sum_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [f, c, zpow_sub₀ hne, zpow_natCast, mul_div_assoc]
  change B (fun s => G s / (s - 1) ^ (m + 1)) = _
  rw [hcongr heq, hadd (continuousOn_finsetSum _ fun j _ => hf j)
    (hg.continuousOn.mono sdiff_subset), hsum]
  have hg0 : B g = 0 := boundaryIntegral_eq_zero _ (hg.differentiableOn.mono hR)
  rw [hg0, add_zero, Finset.sum_eq_single m]
  · have hf_last : f m = fun s => c m * (s - 1)⁻¹ := by
      funext s
      dsimp only [f]
      rw [show (m : ℤ) - (↑(m + 1) : ℤ) = -1 by omega, zpow_neg_one]
    rw [hf_last, hmul]
    dsimp only [B, c]
    rw [boundaryIntegral_ofBounds_inv_sub_eq_two_pi_mul_I (by simpa using ha)
      (by simpa using hb) (by simpa using neg_lt_zero.mpr hY) (by simpa using hY)]
    ring
  · intro j hj hne
    dsimp only [f]
    rw [hmul, hzero _ (by have := Finset.mem_range.mp hj; omega), mul_zero]
  · simp

open RectilinearRectangle in
private lemma shift_integral {a b : ℝ} (hab : a ≤ b) (f : ℂ → ℂ) (R : ℂ)
    (ha : Integrable fun y => f (verticalPoint a y))
    (hb : Integrable fun y => f (verticalPoint b y))
    (hR : ∀ T > (0 : ℝ), (ofBounds a b (-T) T).boundaryIntegral f = R)
    {C p T₀ : ℝ} (hp : p < 0)
    (hbound : ∀ x ∈ Icc a b, ∀ y, T₀ ≤ |y| → ‖f (verticalPoint x y)‖ ≤ C * |y| ^ p) :
    I * ((∫ y : ℝ, f (verticalPoint b y)) - (∫ y : ℝ, f (verticalPoint a y))) = R := by
  have hcv (x : ℝ) (hx : Integrable (fun y => f (verticalPoint x y))) :
      Tendsto (fun T : ℝ => ∫ y in (-T)..T, f (verticalPoint x y)) atTop
        (𝓝 (∫ y : ℝ, f (verticalPoint x y))) :=
    intervalIntegral_tendsto_integral hx tendsto_neg_atTop_atBot tendsto_id
  have hh (d : ℝ) (hd : |d| = 1) :
      Tendsto (fun T : ℝ => ∫ x in a..b, f (verticalPoint x (d * T))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ => C * T ^ p * (b - a)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (neg_pos.mpr hp)).const_mul C).mul_const (b - a)
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_ge_atTop (max T₀ 0)] with T hT
    have hT0 : 0 ≤ T := (le_max_right _ _).trans hT
    have hnorm : |d * T| = T := by rw [abs_mul, hd, one_mul, abs_of_nonneg hT0]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := C * T ^ p) (f := fun x => f (verticalPoint x (d * T))) (fun x hx => by
        rw [uIoc_of_le hab] at hx
        simpa only [hnorm] using hbound x ⟨hx.1.le, hx.2⟩ (d * T)
          (by rw [hnorm]; exact (le_max_left _ _).trans hT))
    simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_right_comm] using h
  have hbot : Tendsto (fun T : ℝ => ∫ x in a..b, f (verticalPoint x (-T))) atTop (𝓝 0) := by
    simpa using hh (-1) (by norm_num)
  have htop : Tendsto (fun T : ℝ => ∫ x in a..b, f (verticalPoint x T)) atTop (𝓝 0) := by
    simpa using hh 1 (by norm_num)
  have hlim := (hbot.sub htop).add (((hcv b hb).sub (hcv a ha)).const_mul I)
  simp only [sub_zero, zero_add] at hlim
  refine tendsto_nhds_unique (hlim.congr' ?_) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have h := hR T hT
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im, ofBounds_second_re,
    ofBounds_second_im, smul_eq_mul, ← verticalPoint.eq_def] at h
  linear_combination h

private lemma integral_log_polynomial (Q : ℝ[X]) {T : ℝ} (hT : 1 ≤ T) :
    (∫ u in (1 : ℝ)..T, u * (2 • Q + Q.derivative).eval (Real.log u)) =
      T ^ 2 * Q.eval (Real.log T) - Q.eval 0 := by
  have hd (u : ℝ) (hu : u ∈ uIcc 1 T) :
      HasDerivAt (fun x : ℝ => x ^ 2 * Q.eval (Real.log x))
        (u * (2 • Q + Q.derivative).eval (Real.log u)) u := by
    rw [uIcc_of_le hT] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    convert (((hasDerivAt_id u).pow 2).mul
      ((Q.hasDerivAt (Real.log u)).comp u (Real.hasDerivAt_log hu0))) using 1
    all_goals first | rfl | (simp [Polynomial.eval_add, nsmul_eq_mul]; field_simp)
  have hi : IntervalIntegrable (fun u => u * (2 • Q + Q.derivative).eval (Real.log u))
      volume 1 T := by
    apply ContinuousOn.intervalIntegrable
    refine continuous_id.continuousOn.mul ?_
    exact (2 • Q + Q.derivative).continuous.continuousOn.comp
      (Real.continuousOn_log.mono fun u hu => by rw [uIcc_of_le hT] at hu; simpa using
        (zero_lt_one.trans_le hu.1).ne') (mapsTo_univ _ _)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

private noncomputable def residuePolynomial (m : ℕ) (H : ℂ → ℂ) : ℝ[X] :=
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.C (((m.choose j : ℂ) * iteratedDeriv (m - j) H 1 / m !).re) *
      Polynomial.X ^ j

private lemma residuePolynomial_eval {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 1)
    (m : ℕ) {T : ℝ} (hT : 0 < T) :
    (iteratedDeriv m (fun s => (T : ℂ) ^ (s + 1) * H s) 1 / m !).re =
      T ^ 2 * (residuePolynomial m H).eval (Real.log T) := by
  let q : ℂ := Real.log T
  have heq : (fun s : ℂ => (T : ℂ) ^ (s + 1) * H s) =
      fun s => (T : ℂ) * (Complex.exp (q * s) * H s) := by
    ext s
    rw [cpow_add _ _ (ofReal_ne_zero.mpr hT.ne'), cpow_one,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hT.ne'), ← ofReal_log hT.le]
    ring
  have he : Complex.exp (q * 1) = T := by
    simp [q, ← Complex.ofReal_exp, Real.exp_log hT]
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (by fun_prop) hH.contDiffAt]
  simp only [iteratedDeriv_cexp_const_mul, he, residuePolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have ht : (T : ℂ) * ((m.choose j : ℂ) * (q ^ j * (T : ℂ)) *
      iteratedDeriv (m - j) H 1) / m ! =
      ((T ^ 2 * Real.log T ^ j : ℝ) : ℂ) *
        ((m.choose j : ℂ) * iteratedDeriv (m - j) H 1 / m !) := by
    simp only [q, ofReal_mul, ofReal_pow]
    ring
  rw [ht, re_ofReal_mul]
  ring

open RectilinearRectangle in
private lemma integrated_error_of_pole {a : ℕ → ℝ} {H : ℂ → ℂ} {d σ b : ℝ}
    (hd : d < σ) (hσ : 0 < σ) (hσ1 : σ < 1) (hb : 1 < b) (m : ℕ)
    (hH : AnalyticOnNhd ℂ H {s : ℂ | d < s.re})
    (hs : LSeriesSummable (fun n => (a n : ℂ)) (b : ℂ))
    (hL : ∀ t, LSeries (fun n => (a n : ℂ)) (verticalPoint b t) /
        (verticalPoint b t * (verticalPoint b t + 1)) =
      H (verticalPoint b t) / (verticalPoint b t - 1) ^ (m + 1))
    {C p t₀ : ℝ} (hp : p < -1)
    (hbound : ∀ x ∈ Icc σ b, ∀ y, t₀ ≤ |y| →
      ‖H (verticalPoint x y) / (verticalPoint x y - 1) ^ (m + 1)‖ ≤ C * |y| ^ p) :
    ∃ P : ℝ[X], ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 ≤ T →
      |∫ u in (1 : ℝ)..T, (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) - u * P.eval (Real.log u)| ≤
        D * T ^ (1 + σ) := by
  -- The primitive of the main term is quadratic in T times a polynomial in log T.
  let Q := residuePolynomial m H
  let P : ℝ[X] := 2 • Q + Q.derivative
  let F := fun s : ℂ => H s / (s - 1) ^ (m + 1)
  have hσb : σ ≤ b := hσ1.le.trans hb.le
  have hopen : IsOpen {s : ℂ | d < s.re} := isOpen_lt continuous_const continuous_re
  have hh1 : (1 : ℂ) ∈ {s : ℂ | d < s.re} := by simpa using hd.trans hσ1
  have hEa (t : ℝ) : verticalPoint σ t ≠ 1 := by
    intro h
    have he : σ = 1 := by simpa using congrArg re h
    linarith
  have hEb (t : ℝ) : verticalPoint b t ≠ 1 := by
    intro h
    have he : b = 1 := by simpa using congrArg re h
    linarith
  have hcont (x : ℝ) (hx : d < x) (hne : ∀ t, verticalPoint x t ≠ 1) :
      Continuous fun t => F (verticalPoint x t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have han : AnalyticAt ℂ H (verticalPoint x t) := hH _ (by simpa using hx)
    exact (han.continuousAt.comp (continuous_verticalPoint x).continuousAt).div
      (((continuous_verticalPoint x).sub continuous_const).pow _).continuousAt
      (pow_ne_zero _ (sub_ne_zero.mpr (hne t)))
  have hi := integrable_of_vertical_bound (hcont σ hd hEa) hp
    (hbound σ ⟨le_rfl, hσb⟩)
  let D₀ := (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖F (verticalPoint σ t)‖
  have hD₀ : 0 ≤ D₀ := by
    exact mul_nonneg (by positivity) (integral_nonneg fun t => norm_nonneg _)
  refine ⟨P, D₀ + |Q.eval 0|, by positivity, fun T hT => ?_⟩
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let G := fun s : ℂ => (T : ℂ) ^ (s + 1) * F s
  have hGc (x : ℝ) (hx : d < x) (hne : ∀ t, verticalPoint x t ≠ 1) :
      Continuous (fun t => G (verticalPoint x t)) :=
    (((continuous_verticalPoint x).add continuous_const).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hT₀.ne'))).mul (hcont x hx hne)
  have hnorm (x y : ℝ) : ‖G (verticalPoint x y)‖ =
      T ^ (x + 1) * ‖F (verticalPoint x y)‖ := by
    simp [G, norm_cpow_eq_rpow_re_of_pos hT₀]
  have hdec : ∀ x ∈ Icc σ b, ∀ y, t₀ ≤ |y| → ‖G (verticalPoint x y)‖ ≤
      (T ^ (b + 1) * C) * |y| ^ p := by
    intro x hx y hy
    rw [hnorm, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hT
      (by linarith [hx.2])) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hbound x hx y hy) (by positivity))
  have hia := integrable_of_vertical_bound (hGc σ hd hEa) hp (hdec σ ⟨le_rfl, hσb⟩)
  have hib := integrable_of_vertical_bound (hGc b (hd.trans_le hσb) hEb) hp
    (hdec b ⟨hσb, le_rfl⟩)
  let N := fun s : ℂ => (T : ℂ) ^ (s + 1) * H s
  have hN : AnalyticOnNhd ℂ N {s : ℂ | d < s.re} := by
    intro s hs
    have hdiff : Differentiable ℂ (fun z : ℂ => (T : ℂ) ^ (z + 1)) := by
      fun_prop (disch := exact Or.inl (ofReal_ne_zero.mpr hT₀.ne'))
    exact (hdiff.analyticAt s).mul (hH s hs)
  have hrect (Y : ℝ) (hY : 0 < Y) : (ofBounds σ b (-Y) Y).boundaryIntegral G =
      2 * (Real.pi : ℂ) * I * (iteratedDeriv m N 1 / m !) := by
    have hG : G = fun s => N s / (s - 1) ^ (m + 1) := by ext s; simp [G, F, N, mul_div_assoc]
    rw [hG]
    apply boundary_repeated_pole hopen hh1 hN m hσ1 hb hY
    intro s hs
    rw [carrier, Complex.Rectangle, Complex.mem_reProdIm] at hs
    simp only [ofBounds_first_re, ofBounds_second_re, uIcc_of_le hσb] at hs
    exact hd.trans_le hs.1.1
  have hshift := shift_integral hσb G _ hia hib hrect (by linarith) hdec
  have hmain : (∫ u in (1 : ℝ)..T, ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) =
      T ^ 2 * Q.eval (Real.log T) +
        ((1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, G (verticalPoint σ t)).re := by
    have hper := perron_integrated (fun n => (a n : ℂ)) (by linarith : 0 < b) hT hs
    simp_rw [hL] at hper
    simp only [← ofReal_sum, intervalIntegral.integral_ofReal] at hper
    change (_ : ℂ) = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, G (verticalPoint b t) at hper
    have hI : I ≠ 0 := I_ne_zero
    have heq : (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, G (verticalPoint b t)) =
        iteratedDeriv m N 1 / m ! +
          (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, G (verticalPoint σ t)) := by
      have hdiff : (∫ t : ℝ, G (verticalPoint b t)) - (∫ t : ℝ, G (verticalPoint σ t)) =
          (2 * (Real.pi : ℂ)) * (iteratedDeriv m N 1 / m !) := by
        apply mul_left_cancel₀ hI
        rw [hshift]
        ring
      rw [sub_eq_iff_eq_add] at hdiff
      rw [hdiff, smul_add]
      simp only [Complex.real_smul, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat]
      congr 1
      field_simp [Real.pi_ne_zero]
    rw [heq] at hper
    simpa [add_re, N, Q, residuePolynomial_eval (hH _ hh1) m hT₀] using congrArg re hper
  have hsum : IntervalIntegrable (fun u : ℝ => ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) volume 1 T := by
    have hi' := (locallyIntegrableOn_abelSummatory (fun n => (a n : ℂ))).integrableOn_compact_subset
      (show Icc (1 : ℝ) T ⊆ Ioi 0 from fun u hu => zero_lt_one.trans_le hu.1) isCompact_Icc
    have hin := intervalIntegrable_iff.mpr
      (hi'.mono_set (by rw [uIoc_of_le hT]; exact Ioc_subset_Icc_self))
    simpa [abelSummatory, abelPartialSum, ← ofReal_sum, Function.comp_def] using
      intervalIntegrable_iff.mpr (reCLM.integrable_comp hin.def')
  have hmainI : IntervalIntegrable (fun u => u * P.eval (Real.log u)) volume 1 T := by
    apply ContinuousOn.intervalIntegrable
    apply continuous_id.continuousOn.mul
    exact P.continuous.continuousOn.comp
      (Real.continuousOn_log.mono fun u hu => by rw [uIcc_of_le hT] at hu; simpa using
        (zero_lt_one.trans_le hu.1).ne') (mapsTo_univ _ _)
  rw [intervalIntegral.integral_sub hsum hmainI, hmain, integral_log_polynomial Q hT]
  have he : |((1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, G (verticalPoint σ t)).re| ≤
      D₀ * T ^ (1 + σ) := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
    simp_rw [hnorm, integral_const_mul]
    dsimp [D₀]
    rw [add_comm σ 1]
    ring_nf
    rfl
  have hQ : |Q.eval 0| ≤ |Q.eval 0| * T ^ (1 + σ) :=
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hT (by linarith))
  rw [add_mul]
  convert (abs_add_le _ _).trans (add_le_add he hQ) using 2
  ring

private lemma cos_norm_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_two]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    ‖Complex.exp (z * I) + Complex.exp (-z * I)‖ ≤
        Real.exp (-z.im) + Real.exp z.im := by
      simpa [Complex.norm_exp] using norm_add_le (Complex.exp (z * I)) (Complex.exp (-z * I))
    _ ≤ Real.exp |z.im| * 2 := by
      linarith [Real.exp_le_exp.mpr (neg_le_abs z.im), Real.exp_le_exp.mpr (le_abs_self z.im)]

private lemma gamma_half_decay (t : ℝ) :
    ‖Gamma (verticalPoint (1 / 2) t)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |t|) := by
  let z := verticalPoint (1 / 2) t
  have hc : 1 - z = starRingEnd ℂ z := by
    apply Complex.ext <;> norm_num [z]
  have hz : (Real.pi : ℂ) * z = Real.pi / 2 + ((Real.pi * t : ℝ) : ℂ) * I := by
    simp [z, verticalPoint]
    ring
  have hs : Complex.sin ((Real.pi : ℂ) * z) = Real.cosh (Real.pi * t) := by
    rw [hz, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.cos_mul_I,
      Complex.ofReal_cosh]
    ring
  have h := congrArg norm (Gamma_mul_Gamma_one_sub z)
  rw [hc, Gamma_conj, norm_mul, norm_conj, hs, norm_div, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (Real.cosh_pos _).le, ← sq] at h
  have hcosh : Real.exp (Real.pi * |t|) ≤ 2 * Real.cosh (Real.pi * t) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |t|))]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
  change ‖Gamma z‖ ^ 2 ≤ _
  rw [h, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
    div_le_iff₀ (Real.cosh_pos _)]
  have he : (2 : ℝ) * (-(Real.pi / 2) * |t|) = -(Real.pi * |t|) := by ring
  norm_cast
  rw [he, Real.exp_neg]
  rw [show 2 * Real.pi * (Real.exp (Real.pi * |t|))⁻¹ * Real.cosh (Real.pi * t) =
    (Real.exp (Real.pi * |t|))⁻¹ * (Real.pi * (2 * Real.cosh (Real.pi * t))) by ring]
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).2 (by
    rw [mul_comm (Real.exp (Real.pi * |t|))]
    exact mul_le_mul_of_nonneg_left hcosh Real.pi_pos.le)

private noncomputable def gammaCos (s : ℂ) : ℂ := Gamma s * Complex.cos (Real.pi * s / 2)

private lemma gammaCos_bound {x : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ |t| →
      ‖gammaCos (verticalPoint x t)‖ ≤ C * |t| ^ (x - 1 / 2) := by
  let B := Real.sqrt (2 * Real.pi)
  have hcos (z : ℂ) : ‖Complex.cos (Real.pi * z / 2)‖ ≤
      Real.exp (Real.pi / 2 * |z.im|) := by
    have him : ((Real.pi : ℂ) * z / 2).im = Real.pi / 2 * z.im := by
      simp [div_ofNat_im]
      ring
    rw [← abs_of_pos (show 0 < Real.pi / 2 by positivity), ← abs_mul, ← him]
    exact cos_norm_le_exp _
  have h₀ (t : ℝ) : ‖gammaCos (verticalPoint (1 / 2) t)‖ ≤ B := by
    rw [gammaCos, norm_mul]
    refine (mul_le_mul (gamma_half_decay t) (hcos _) (norm_nonneg _) (by positivity)).trans ?_
    rw [verticalPoint_im, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, mul_one]
  have h₁ (t : ℝ) : ‖gammaCos (verticalPoint (3 / 2) t)‖ ≤ B * (1 + |t|) := by
    let z := verticalPoint (1 / 2) t
    have hz : verticalPoint (3 / 2) t = z + 1 := by
      apply Complex.ext <;> norm_num [z]
    have hz0 : z ≠ 0 := by
      intro h
      have := congrArg re h
      norm_num [z] at this
    rw [gammaCos, hz, Gamma_add_one _ hz0, norm_mul, norm_mul, mul_assoc]
    have hbound : ‖Gamma z‖ * ‖Complex.cos (Real.pi * (z + 1) / 2)‖ ≤ B := by
      refine (mul_le_mul (gamma_half_decay t) (hcos _) (norm_nonneg _) (by positivity)).trans ?_
      simp only [z, add_im, one_im, add_zero, verticalPoint_im]
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have hn : ‖z‖ ≤ 1 + |t| := (norm_le_abs_re_add_abs_im z).trans (by norm_num [z])
    exact (mul_le_mul hn hbound (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  have hrough : ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖gammaCos z‖ ≤ D * Real.exp (Real.pi / 2 * |z.im|) := by
    have hcont : ContinuousOn Real.Gamma (Icc (1 / 2) (3 / 2)) := by
      intro y hy
      have hn : ∀ n : ℕ, (y : ℂ) ≠ -n := by
        intro n h
        have he := congrArg re h
        simp at he
        linarith [hy.1, Nat.cast_nonneg (α := ℝ) n]
      exact (continuous_re.continuousAt.comp
        ((continuousAt_Gamma _ hn).comp continuous_ofReal.continuousAt)).continuousWithinAt
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max D 0, le_max_right _ _, fun z hl hr => ?_⟩
    rw [gammaCos, norm_mul]
    apply mul_le_mul _ (hcos z) (norm_nonneg _) (le_max_right _ _)
    exact (norm_Gamma_le_Gamma_re (by linarith)).trans ((le_abs_self _).trans
      ((hD z.re ⟨hl, hr⟩).trans (le_max_left _ _)))
  obtain ⟨D, hD, hrough⟩ := hrough
  refine ⟨2 * B * Real.exp (9 / 4) * 2, by positivity, fun t ht => ?_⟩
  -- The Gaussian makes the weighted gamma factor bounded on the closed strip.
  let A := 1 + |t|
  have hA : 1 ≤ A := le_add_of_nonneg_right (abs_nonneg _)
  let f := fun z : ℂ => gammaCos z * (A : ℂ) ^ ((1 / 2 : ℂ) - z) *
    Complex.exp ((z - (t : ℂ) * I) ^ 2)
  have hfn (z : ℂ) : ‖f z‖ = ‖gammaCos z‖ * A ^ (1 / 2 - z.re) *
      Real.exp (z.re ^ 2 - (z.im - t) ^ 2) := by
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos (show 0 < A by linarith), Complex.norm_exp]
    congr 2
    · norm_num
    · rw [pow_two]
      simp [mul_re]
      ring
  have hfd : DiffContOnCl ℂ f (HadamardThreeLines.verticalStrip (1 / 2) (3 / 2)) := by
    have hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re} := by
      intro z hz
      have hΓ : DifferentiableAt ℂ Gamma z := differentiableAt_Gamma z (by
        intro n h
        have hn : 0 ≤ (n : ℝ) := by positivity
        have hz' : 0 < z.re := hz
        rw [h] at hz'
        simp at hz'
        linarith)
      exact (show DifferentiableAt ℂ f z by
        unfold f gammaCos
        fun_prop (disch := first | exact hΓ | exact Or.inl (ofReal_ne_zero.mpr (by linarith)))
        ).differentiableWithinAt
    apply DifferentiableOn.diffContOnCl (hdiff.mono ?_)
    intro z hz
    have hz' := closure_minimal (show HadamardThreeLines.verticalStrip (1 / 2) (3 / 2) ⊆
        {z : ℂ | 1 / 2 ≤ z.re} from fun w hw => hw.1.le)
      (isClosed_le continuous_const continuous_re) hz
    exact (show (0 : ℝ) < 1 / 2 by norm_num).trans_le hz'
  have hbdd : BddAbove ((norm ∘ f) '' HadamardThreeLines.verticalClosedStrip (1 / 2) (3 / 2)) := by
    refine ⟨D * Real.exp (9 / 4 + Real.pi / 2 * |t| + (Real.pi / 2) ^ 2), ?_⟩
    rintro _ ⟨z, ⟨hl, hr⟩, rfl⟩
    rw [Function.comp_apply, hfn]
    have hZ : A ^ (1 / 2 - z.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (hrough z hl hr) hZ (by positivity) (by positivity)) (by positivity)).trans ?_
    rw [mul_one, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hD
    apply Real.exp_le_exp.mpr
    have habs : |z.im| ≤ |z.im - t| + |t| := by
      simpa using (abs_add_le (z.im - t) t)
    nlinarith [mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ Real.pi / 2),
      sq_nonneg (|z.im - t| - Real.pi / 2), sq_abs (z.im - t),
      mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ 3 / 2 + z.re)]
  let C := 2 * B * Real.exp (9 / 4)
  have hA₀ : 0 < A := by linarith
  have hfe (z : ℂ) : z = verticalPoint z.re z.im := by
    apply Complex.ext <;> simp
  have hb₀ : ∀ z ∈ re ⁻¹' {(1 / 2 : ℝ)}, ‖f z‖ ≤ C := by
    intro z hz
    have hzr : z.re = 1 / 2 := hz
    rw [hfn, hzr, sub_self, Real.rpow_zero, mul_one]
    have hz' : ‖gammaCos z‖ ≤ B := by nth_rw 1 [hfe z, hzr]; exact h₀ _
    calc
      _ ≤ B * Real.exp (9 / 4) := by
        apply mul_le_mul hz' (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
        nlinarith
      _ ≤ C := by
        dsimp [C]
        linarith [mul_nonneg (by positivity : 0 ≤ B) (Real.exp_pos (9 / 4)).le]
  have hb₁ : ∀ z ∈ re ⁻¹' {(3 / 2 : ℝ)}, ‖f z‖ ≤ C := by
    intro z hz
    have hzr : z.re = 3 / 2 := hz
    have hz' : ‖gammaCos z‖ ≤ B * (1 + |z.im|) := by nth_rw 1 [hfe z, hzr]; exact h₁ _
    have hh : 1 + |z.im| ≤ A * (1 + |z.im - t|) := by
      have habs : |z.im| ≤ |z.im - t| + |t| := by simpa using abs_add_le (z.im - t) t
      dsimp [A]
      nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg (z.im - t))]
    have hsmall : (1 + |z.im - t|) * Real.exp (-((z.im - t) ^ 2)) ≤ 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h := Real.add_one_le_exp ((z.im - t) ^ 2)
      nlinarith [sq_abs (z.im - t), sq_nonneg (|z.im - t| - 1)]
    rw [hfn, hzr, show (1 / 2 - 3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    calc
      _ ≤ B * (A * (1 + |z.im - t|)) * A⁻¹ * Real.exp ((3 / 2 : ℝ) ^ 2 - (z.im - t) ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (hz'.trans (mul_le_mul_of_nonneg_left hh (by positivity))) (by positivity))
          (by positivity)
      _ = B * Real.exp (9 / 4) * ((1 + |z.im - t|) * Real.exp (-((z.im - t) ^ 2))) := by
        rw [Real.exp_sub, show (3 / 2 : ℝ) ^ 2 = 9 / 4 by norm_num, Real.exp_neg]
        field_simp [hA₀.ne']
      _ ≤ C := by
        dsimp [C]
        nlinarith [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ B * Real.exp (9 / 4))]
  have hi := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (by norm_num)
    (z := verticalPoint x t) (by exact ⟨by simpa only [verticalPoint_re] using hx,
      by simpa only [verticalPoint_re] using hx'⟩) hfd hbdd hb₀ hb₁
  have hC : 0 < C := by
    dsimp [C, B]
    positivity
  rw [← Real.rpow_add hC, sub_add_cancel, Real.rpow_one, hfn] at hi
  simp only [verticalPoint_re, verticalPoint_im, sub_self, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at hi
  have hf' : ‖gammaCos (verticalPoint x t)‖ ≤ C * A ^ (x - 1 / 2) := by
    have hpow : A ^ (1 / 2 - x) * A ^ (x - 1 / 2) = 1 := by
      rw [← Real.rpow_add hA₀, sub_add_sub_cancel, sub_self, Real.rpow_zero]
    have h' := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ A ^ (x - 1 / 2))
    have heq : ‖gammaCos (verticalPoint x t)‖ * A ^ (1 / 2 - x) * Real.exp (x ^ 2) *
        A ^ (x - 1 / 2) = ‖gammaCos (verticalPoint x t)‖ * Real.exp (x ^ 2) := by
      calc
        _ = (‖gammaCos (verticalPoint x t)‖ * Real.exp (x ^ 2)) *
            (A ^ (1 / 2 - x) * A ^ (x - 1 / 2)) := by ring
        _ = _ := by rw [hpow, mul_one]
    rw [heq] at h'
    exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h'
  refine hf'.trans ?_
  have hAx : A ≤ 2 * |t| := by dsimp [A]; linarith
  have htwo : (2 : ℝ) ^ (x - 1 / 2) ≤ 2 := by
    convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : x - 1 / 2 ≤ 1) using 1
    simp
  calc
    C * A ^ (x - 1 / 2) ≤ C * (2 * |t|) ^ (x - 1 / 2) := by gcongr
    _ = C * ((2 : ℝ) ^ (x - 1 / 2) * |t| ^ (x - 1 / 2)) := by
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
    _ ≤ C * 2 * |t| ^ (x - 1 / 2) := by
      rw [mul_assoc C 2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (by positivity)) hC.le

private lemma zeta_ne_zero_rh (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro h0
  apply hs.ne'
  apply hRH s h0 _ hs1
  rintro ⟨n, rfl⟩
  simp at hs
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma normalized_log_on_ball {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 r)) (hn : ∀ z ∈ Metric.ball 0 r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 r) ∧ g 0 = 0 ∧
      ∀ z ∈ Metric.ball 0 r, f z = f 0 * Complex.exp (g z) := by
  let D := Metric.ball (0 : ℂ) r
  have ho : IsOpen D := Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self hr
  have hqd : DifferentiableOn ℂ (fun z => deriv f z / f z) D :=
    ((hd.analyticOnNhd ho).deriv.differentiableOn).div hd hn
  obtain ⟨g, hg0, hg⟩ := hqd.isExactOn_ball.with_val_at (0 : ℂ) (0 : ℂ)
  refine ⟨g, fun z hz => (hg z hz).differentiableAt.differentiableWithinAt, hg0, ?_⟩
  let F := fun z : ℂ => f z / Complex.exp (g z)
  have hF (z : ℂ) (hz : z ∈ D) : HasDerivAt F 0 z := by
    have h := ((hd.differentiableAt (ho.mem_nhds hz)).hasDerivAt).div
      ((hg z hz).cexp) (Complex.exp_ne_zero _)
    convert h using 1
    field_simp [hn z hz, Complex.exp_ne_zero]
    ring
  intro z hz
  have h := ho.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hF w hw).deriv) hz h0
  simpa [F, hg0, div_eq_iff (Complex.exp_ne_zero _)] using h

private lemma invZeta_strip_growth (hRH : RiemannHypothesis) {a : ℝ}
    (ha : 1 / 2 < a) (ha' : a ≤ 1) (b : ℝ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 4 ≤ |s.im| →
      ‖invRiemannZeta s‖ ≤ C * |s.im| ^ A := by
  obtain ⟨K, P, hK, hP, hright⟩ := exists_norm_invRiemannZeta_le_rpow (max 2 b)
  obtain ⟨B, q, hB, hq, hupper⟩ := exists_norm_riemannZeta_le_rpow
    (σ₀ := 1 / 2) (by norm_num) 4
  -- Keep the disk in the zero-free half-plane and center it on the line of real part two.
  let R := (2 - a + 3 / 2) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 3 / 2 := by dsimp [R]; linarith
  have hR2 : 0 < R - (2 - a) := by dsimp [R]; linarith
  let L := max 1 B * max 1 K * (2 : ℝ) ^ q
  have hL : 1 ≤ L := by
    apply one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (le_max_left _ _) (le_max_left _ _))
    exact Real.one_le_rpow (by norm_num) hq
  let M := 2 * R / (R - (2 - a))
  have hM : 0 ≤ M := by positivity
  refine ⟨max 1 K * L ^ M * Real.exp M, P + M * (q + P), by positivity, by positivity, ?_⟩
  intro s hs hsb ht
  have ht1 : 1 ≤ |s.im| := by linarith
  have ht0 : 0 < |s.im| := by linarith
  by_cases hs2 : 2 ≤ s.re
  · refine (hright s (by linarith) (hsb.trans (le_max_right _ _)) (by linarith)).trans ?_
    apply mul_le_mul
    · refine (le_max_right 1 K).trans ?_
      exact le_mul_of_one_le_right
        (by positivity : 0 ≤ max 1 K * L ^ M) (Real.one_le_exp hM) |>.trans'
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hL hM))
    · exact Real.rpow_le_rpow_of_exponent_le ht1 (by
        linarith [mul_nonneg hM (add_nonneg hq hP)])
    · positivity
    · positivity
  have ht2 : 2 ≤ |s.im| := by linarith
  let c := verticalPoint 2 s.im
  let f := fun z : ℂ => riemannZeta (c + z)
  have hw (z : ℂ) (hz : z ∈ Metric.ball 0 R) :
      1 / 2 < (c + z).re ∧ (c + z).re ≤ 4 ∧ 1 ≤ |(c + z).im| ∧
        |(c + z).im| ≤ 2 * |s.im| := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hr := abs_re_le_norm z
    have hi := abs_im_le_norm z
    have hhi := abs_add_le s.im z.im
    have hlo : |s.im| ≤ |s.im + z.im| + |z.im| := by
      simpa using abs_add_le (s.im + z.im) (-z.im)
    simp only [c, add_re, add_im, verticalPoint_re, verticalPoint_im]
    exact ⟨by linarith [neg_abs_le z.re], by linarith [le_abs_self z.re], by linarith, by linarith⟩
  have hne1 (z : ℂ) (hz : z ∈ Metric.ball 0 R) : c + z ≠ 1 := by
    intro h
    have h' := (hw z hz).2.2.1
    norm_num [h] at h'
  have hfn (z : ℂ) (hz : z ∈ Metric.ball 0 R) : f z ≠ 0 :=
    zeta_ne_zero_rh hRH (hw z hz).1 (hne1 z hz)
  obtain ⟨g, hgd, hg0, hg⟩ := normalized_log_on_ball hR0
    (f := f) (fun z hz => ((differentiableAt_riemannZeta (hne1 z hz)).comp z
      ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt) hfn
  have hc1 : c ≠ 1 := by
    intro h
    have := congrArg re h
    norm_num [c] at this
  have hc : ‖(f 0)⁻¹‖ ≤ max 1 K * |s.im| ^ P := by
    have h := hright c (by simp [c]) (by simp [c])
      (by simpa [c] using ht2)
    rw [invRiemannZeta, ite_eq_right hc1, show c.im = s.im from verticalPoint_im _ _] at h
    simpa only [f, add_zero] using h.trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 K) (by positivity : 0 ≤ |s.im| ^ P))
  have hlog (z : ℂ) (hz : z ∈ Metric.ball 0 R) :
      (g z).re ≤ Real.log L + (q + P) * Real.log |s.im| + 1 := by
    obtain ⟨hre, hre', him, him'⟩ := hw z hz
    have hgf : Complex.exp (g z) = f z * (f 0)⁻¹ := by
      rw [hg z hz]
      field_simp [hfn 0 (Metric.mem_ball_self hR0)]
    have h := hupper (c + z) hre.le hre' him
    have hh : Real.exp (g z).re ≤ L * |s.im| ^ (q + P) := by
      rw [← Complex.norm_exp, hgf, norm_mul]
      have h1 : ‖f z‖ ≤ max 1 B * (2 * |s.im|) ^ q := by
        refine h.trans ?_
        gcongr
        exact le_max_right _ _
      calc
        _ ≤ max 1 B * (2 * |s.im|) ^ q * (max 1 K * |s.im| ^ P) := by gcongr
        _ = L * |s.im| ^ (q + P) := by
          rw [Real.mul_rpow (by norm_num) (abs_nonneg _), Real.rpow_add ht0]
          dsimp [L]
          ring
    have hL0 : 0 < L := one_pos.trans_le hL
    have h := Real.log_le_log (Real.exp_pos _) hh
    rw [Real.log_exp, Real.log_mul hL0.ne' (Real.rpow_pos_of_pos ht0 _).ne',
      Real.log_rpow ht0] at h
    linarith
  let Z := Real.log L + (q + P) * Real.log |s.im| + 1
  have hZ : 0 < Z := by
    dsimp [Z]
    linarith [Real.log_nonneg hL, mul_nonneg (add_nonneg hq hP) (Real.log_nonneg ht1)]
  have hsz : ‖s - c‖ = 2 - s.re := by
    have h : s - c = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c]
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hball : s - c ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, hsz]
    linarith
  have hbc := Complex.borelCaratheodory hZ hgd hlog hR0 hball
  simp only [hg0, norm_zero, zero_mul, zero_div, add_zero] at hbc
  have hbc' : ‖g (s - c)‖ ≤ M * Z := by
    rw [hsz] at hbc
    refine hbc.trans ?_
    dsimp [M]
    rw [div_mul_eq_mul_div]
    apply div_le_div₀ (by positivity)
    · calc
        2 * Z * (2 - s.re) ≤ 2 * Z * R := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    · exact hR2
    · linarith
  have he := hg (s - c) hball
  have heq : riemannZeta s = f 0 * Complex.exp (g (s - c)) := by simpa [f] using he
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at ht
  rw [invRiemannZeta, ite_eq_right hs1, heq, mul_inv, norm_mul, ← Complex.exp_neg,
    Complex.norm_exp, neg_re]
  refine (mul_le_mul hc (Real.exp_le_exp.mpr ((neg_le_abs _).trans
    ((abs_re_le_norm _).trans hbc'))) (by positivity) (by positivity)).trans_eq ?_
  -- Absorb the constant from Borel–Carathéodory into the polynomial bound.
  have heM : Real.exp (M * Z) = L ^ M * |s.im| ^ (M * (q + P)) * Real.exp M := by
    dsimp [Z]
    rw [mul_add, mul_add, Real.exp_add, Real.exp_add,
      Real.rpow_def_of_pos (one_pos.trans_le hL), Real.rpow_def_of_pos ht0, mul_one]
    ring_nf
  rw [heM, Real.rpow_add ht0]
  ring

private lemma norm_LSeries_bound (a : ℕ → ℂ) {c : ℝ} (hc : LSeriesSummable a (c : ℂ))
    {s : ℂ} (hs : c ≤ s.re) :
    ‖LSeries a s‖ ≤ ∑' n, ‖LSeries.term a (c : ℂ) n‖ := by
  have hb : (c : ℂ).re ≤ s.re := by simpa using hs
  exact (norm_tsum_le_tsum_norm (summable_norm_iff.mpr (hc.of_re_le_re hb))).trans
    (Summable.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re a hb)
      (summable_norm_iff.mpr (hc.of_re_le_re hb)) (summable_norm_iff.mpr hc))

private lemma zeta_left_of_rh (hRH : RiemannHypothesis) {σ ε : ℝ}
    (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ t : ℝ, T₀ ≤ |t| →
      ‖riemannZeta (verticalPoint σ t)‖ ≤ C * |t| ^ (1 / 2 - σ + ε) := by
  obtain ⟨K, hK, hΓ⟩ := gammaCos_bound
    (show 1 / 2 ≤ 1 - σ by linarith) (show 1 - σ ≤ 3 / 2 by linarith)
  obtain ⟨B, T, hB⟩ := zeta_le_rpow_of_riemannHypothesis hRH ε hε
  refine ⟨2 * K * max B 0, max 1 T, by positivity, fun t ht => ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
  let w := verticalPoint (1 - σ) (-t)
  have hw : 1 - w = verticalPoint σ t := by
    apply Complex.ext <;> simp [w]
  have hne : ∀ n : ℕ, w ≠ -n := by
    intro n h
    have h' := congrArg re h
    simp [w] at h'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne1 : w ≠ 1 := by
    intro h
    have h' := congrArg re h
    simp [w] at h'
    linarith
  rw [← hw, riemannZeta_one_sub hne hne1]
  have he : 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Gamma w * Complex.cos (Real.pi * w / 2) *
        riemannZeta w = ((2 : ℂ) * (2 * Real.pi) ^ (-w)) * gammaCos w * riemannZeta w := by
    unfold gammaCos
    ring
  rw [he, norm_mul, norm_mul]
  have hc : ‖(2 : ℂ) * (2 * Real.pi) ^ (-w)‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_two, ← ofReal_ofNat (n := 2), ← ofReal_mul,
      norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    exact mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Real.pi_gt_three]) (by simp [w]; linarith))
  have hΓ' : ‖gammaCos w‖ ≤ K * |t| ^ (1 / 2 - σ) := by
    have h := hΓ (-t) (by rwa [abs_neg])
    simpa only [w, abs_neg, show 1 - σ - 1 / 2 = 1 / 2 - σ by ring] using h
  have hζ : ‖riemannZeta w‖ ≤ max B 0 * |t| ^ ε := by
    have h := hB (1 - σ) (-t) (by linarith) (by linarith)
      (by rw [abs_neg]; exact (le_max_right _ _).trans ht)
    exact h.trans (by rw [abs_neg]; gcongr; exact le_max_left _ _)
  calc
    _ ≤ 2 * (K * |t| ^ (1 / 2 - σ)) * (max B 0 * |t| ^ ε) := by
      gcongr
    _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le ht1)]; ring

private lemma edge_bound_to_strip {H : ℂ → ℂ} {d σ b : ℝ}
    (hd : d < σ) (hσ : 0 < σ) (hσ1 : σ < 1) (hb : 1 < b)
    (hH : AnalyticOnNhd ℂ H {z : ℂ | d < z.re}) (N : ℕ)
    {C A t₀ : ℝ} (hA : 0 ≤ A)
    (hpoly : ∀ x ∈ Icc σ b, ∀ t, t₀ ≤ |t| → ‖H (verticalPoint x t)‖ ≤ C * |t| ^ A)
    {D t₁ : ℝ}
    (hline : ∀ x ∈ ({σ, b} : Set ℝ), ∀ t, t₁ ≤ |t| →
      ‖H (verticalPoint x t) / (verticalPoint x t - 1) ^ N‖ ≤ D * |t| ^ (-(5 / 4 : ℝ))) :
    ∃ K T₀ : ℝ, ∀ x ∈ Icc σ b, ∀ t, T₀ ≤ |t| →
      ‖H (verticalPoint x t) / (verticalPoint x t - 1) ^ N‖ ≤ K * |t| ^ (-(5 / 4 : ℝ)) := by
  have hσb : σ < b := hσ1.trans hb
  -- Use a weight with no pole in the strip to apply Phragmén–Lindelöf.
  let f := fun z : ℂ => (H z / (z + 1) ^ N) * (z + 1) ^ ((5 / 4 : ℝ) : ℂ)
  have hfd : DifferentiableOn ℂ f {z : ℂ | max d 0 < z.re} := by
    intro z hz
    have hz1 : (z + 1) ≠ 0 := by
      intro h
      have h' := congrArg re h
      simp at h'
      linarith [lt_of_le_of_lt (le_max_right d 0) hz]
    have hz' : max d 0 < z.re := hz
    have hdz : d < z.re := (le_max_left d 0).trans_lt hz'
    have hhd := (hH z hdz).differentiableAt
    have hweight : DifferentiableAt ℂ (fun z : ℂ => (z + 1) ^ ((5 / 4 : ℝ) : ℂ)) z :=
      (differentiableAt_id.add_const 1).cpow_const (by
        left
        have := (le_max_right d 0).trans_lt hz'
        change 0 < (z + 1).re
        simp
        linarith)
    exact (((hhd.div ((differentiableAt_id.add_const 1).pow N)
      (pow_ne_zero _ hz1)).mul hweight).differentiableWithinAt)
  have hstrip : DiffContOnCl ℂ f (re ⁻¹' Ioo σ b) :=
    (hfd.mono (fun z hz => (max_lt hd hσ).trans_le
      (closure_minimal (show re ⁻¹' Ioo σ b ⊆ {z : ℂ | σ ≤ z.re} from fun w hw => hw.1.le)
        (isClosed_le continuous_const continuous_re) hz))).diffContOnCl
  have hgeom (x t : ℝ) (hx : x ∈ Icc σ b) (ht : 1 ≤ |t|) :
      |t| ≤ ‖verticalPoint x t + 1‖ ∧ |t| ≤ ‖verticalPoint x t - 1‖ ∧
        ‖verticalPoint x t + 1‖ ≤ (b + 2) * |t| ∧
        ‖verticalPoint x t - 1‖ ≤ (b + 2) * |t| := by
    let z := verticalPoint x t
    have hp := abs_im_le_norm (z + 1)
    have hm := abs_im_le_norm (z - 1)
    refine ⟨by simpa [z] using hp, by simpa [z] using hm, ?_, ?_⟩
    · refine (norm_le_abs_re_add_abs_im (z + 1)).trans ?_
      simp only [z, add_re, one_re, add_im, one_im, add_zero, verticalPoint_re, verticalPoint_im]
      rw [abs_of_nonneg (by linarith [hx.1])]
      nlinarith [hx.2, mul_nonneg (by linarith : 0 ≤ b + 1) (sub_nonneg.mpr ht)]
    · refine (norm_le_abs_re_add_abs_im (z - 1)).trans ?_
      simp only [z, sub_re, one_re, sub_im, one_im, sub_zero, verticalPoint_re, verticalPoint_im]
      have hh : |x - 1| ≤ b + 1 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      nlinarith [mul_nonneg (by linarith : 0 ≤ b + 1) (sub_nonneg.mpr ht)]
  have hn (z : ℂ) :
      ‖f z‖ = ‖H z‖ / ‖z + 1‖ ^ N * ‖z + 1‖ ^ (5 / 4 : ℝ) := by
    simp only [f, norm_mul, norm_div, norm_pow, norm_cpow_real]
  have hratio (x t : ℝ) (hx : x ∈ Icc σ b) (ht : 1 ≤ |t|) :
      ‖f (verticalPoint x t)‖ =
        ‖H (verticalPoint x t) / (verticalPoint x t - 1) ^ N‖ *
          (‖verticalPoint x t - 1‖ / ‖verticalPoint x t + 1‖) ^ N *
          ‖verticalPoint x t + 1‖ ^ (5 / 4 : ℝ) := by
    obtain ⟨h1, h2, -, -⟩ := hgeom x t hx ht
    rw [hn, norm_div, norm_pow, div_pow]
    field_simp [ne_of_gt (show 0 < ‖verticalPoint x t - 1‖ by linarith)]
  have hpoly' : ∀ x ∈ Icc σ b, ∀ t, max t₀ 1 ≤ |t| →
      ‖f (verticalPoint x t)‖ ≤
        (max C 0 * (b + 2) ^ (5 / 4 : ℝ)) * |t| ^ (A + 5 / 4) := by
    intro x hx t ht
    have ht' : 1 ≤ |t| := (le_max_right _ _).trans ht
    obtain ⟨h1, -, h3, -⟩ := hgeom x t hx ht'
    have hpos : 0 < |t| := zero_lt_one.trans_le ht'
    rw [hn]
    calc
      _ ≤ (max C 0 * |t| ^ A) * ((b + 2) * |t|) ^ (5 / 4 : ℝ) := by
        apply mul_le_mul
        · refine (div_le_self (norm_nonneg _) (one_le_pow₀ (ht'.trans h1))).trans ?_
          exact (hpoly x hx t ((le_max_left _ _).trans ht)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · exact Real.rpow_le_rpow (norm_nonneg _) h3 (by norm_num)
        · positivity
        · positivity
      _ = _ := by rw [Real.mul_rpow (by linarith) (abs_nonneg _), Real.rpow_add hpos]; ring
  let u := Real.pi / (2 * (b - σ))
  have hu : 0 < u := by dsimp [u]; positivity
  have hgr : ∃ c < Real.pi / (b - σ), ∃ B,
      f =O[comap (|im ·|) atTop ⊓ 𝓟 (re ⁻¹' Ioo σ b)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨u, ?_, (A + 5 / 4) / u, Asymptotics.IsBigO.of_bound
      (max C 0 * (b + 2) ^ (5 / 4 : ℝ)) ?_⟩
    · dsimp [u]
      rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
      linarith [div_pos Real.pi_pos (sub_pos.mpr hσb)]
    · apply eventually_inf_principal.mpr
      filter_upwards [(eventually_ge_atTop (max t₀ 1)).comap (|im ·|)] with z hz hz'
      have hzr : z = verticalPoint z.re z.im := by apply Complex.ext <;> simp
      have h := hpoly' z.re ⟨hz'.1.le, hz'.2.le⟩ z.im hz
      rw [← hzr] at h
      refine h.trans ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le ((le_max_right _ _).trans hz))]
      apply Real.exp_le_exp.mpr
      have him : 0 < |z.im| := zero_lt_one.trans_le ((le_max_right _ _).trans hz)
      have hlog : Real.log |z.im| ≤ |z.im| :=
        (Real.log_le_sub_one_of_pos him).trans (sub_le_self _ zero_le_one)
      have hE : u * |z.im| ≤ Real.exp (u * |z.im|) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      rw [div_mul_eq_mul_div, le_div_iff₀ hu]
      calc
        _ = (A + 5 / 4) * (u * Real.log |z.im|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hlog hu.le).trans hE) (by positivity)
  let R := max t₁ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hedges (x : ℝ) (hx : x ∈ ({σ, b} : Set ℝ)) :
      ∃ M : ℝ, ∀ t, ‖f (verticalPoint x t)‖ ≤ M := by
    have hx' : x ∈ Icc σ b := by
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hc : Continuous (fun t => f (verticalPoint x t)) :=
      hfd.continuousOn.comp_continuous (continuous_verticalPoint x)
        (fun t => by simpa using (max_lt hd hσ).trans_le hx'.1)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max B (max D 0 * (b + 2) ^ N * (b + 2) ^ (5 / 4 : ℝ)), fun t => ?_⟩
    by_cases ht : |t| ≤ R
    · exact (hB t (abs_le.mp ht)).trans (le_max_left _ _)
    · have htR : R ≤ |t| := le_of_not_ge ht
      have ht1 : 1 ≤ |t| := (le_max_right _ _).trans htR
      have ht0 : 0 < |t| := zero_lt_one.trans_le ht1
      obtain ⟨h1, -, h3, h4⟩ := hgeom x t hx' ht1
      have hquot : ‖verticalPoint x t - 1‖ / ‖verticalPoint x t + 1‖ ≤ b + 2 := by
        rw [div_le_iff₀ (by linarith)]
        exact h4.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
      apply le_trans _ (le_max_right _ _)
      rw [hratio x t hx' ht1]
      calc
        _ ≤ (max D 0 * |t| ^ (-(5 / 4 : ℝ))) * (b + 2) ^ N *
            ((b + 2) * |t|) ^ (5 / 4 : ℝ) := by
          gcongr
          exact (hline x hx t ((le_max_left _ _).trans htR)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        _ = _ := by
          rw [Real.mul_rpow (by linarith) (abs_nonneg _)]
          rw [show max D 0 * |t| ^ (-(5 / 4 : ℝ)) * (b + 2) ^ N *
            ((b + 2) ^ (5 / 4 : ℝ) * |t| ^ (5 / 4 : ℝ)) =
             max D 0 * (b + 2) ^ N * (b + 2) ^ (5 / 4 : ℝ) *
                (|t| ^ (-(5 / 4 : ℝ)) * |t| ^ (5 / 4 : ℝ)) by ring,
            ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]
  obtain ⟨L, hL⟩ := hedges σ (by simp)
  obtain ⟨U, hU⟩ := hedges b (by simp)
  let V := max (max L U) 0
  have hV (z : ℂ) (hz : σ ≤ z.re) (hz' : z.re ≤ b) : ‖f z‖ ≤ V := by
    have hface (x : ℝ) (B : ℝ) (hB : ∀ t, ‖f (verticalPoint x t)‖ ≤ B) (hBV : B ≤ V)
        (w : ℂ) (hw : w.re = x) : ‖f w‖ ≤ V := by
      have heq : w = verticalPoint x w.im := by apply Complex.ext <;> simp [hw]
      nth_rw 1 [heq]
      exact (hB _).trans hBV
    exact PhragmenLindelof.vertical_strip hstrip hgr
      (hface _ _ hL ((le_max_left _ _).trans (le_max_left _ _)))
      (hface _ _ hU ((le_max_right _ _).trans (le_max_left _ _))) hz hz'
  refine ⟨V * (b + 2) ^ N, 1, fun x hx t ht => ?_⟩
  let z := verticalPoint x t
  obtain ⟨h1, h2, h3, -⟩ := hgeom x t hx ht
  have ht0 : 0 < |t| := zero_lt_one.trans_le ht
  have hquot : ‖z + 1‖ / ‖z - 1‖ ≤ b + 2 := by
    exact (div_le_iff₀ (by linarith)).2 (h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith)))
  have he : ‖H z / (z - 1) ^ N‖ =
      ‖f z‖ * (‖z + 1‖ / ‖z - 1‖) ^ N * ‖z + 1‖ ^ (-(5 / 4 : ℝ)) := by
    rw [hn, Real.rpow_neg (norm_nonneg _), norm_div, norm_pow, div_pow]
    field_simp [ne_of_gt (show 0 < ‖z + 1‖ by linarith),
      ne_of_gt (Real.rpow_pos_of_pos (show 0 < ‖z + 1‖ by linarith) (5 / 4))]
  rw [he]
  apply mul_le_mul (mul_le_mul (hV z (by simpa [z] using hx.1) (by simpa [z] using hx.2))
    (pow_le_pow_left₀ (by positivity) hquot _) (by positivity) (le_max_right _ _))
  · exact Real.rpow_le_rpow_of_nonpos ht0 h1 (by norm_num)
  · positivity
  · positivity

private lemma invZeta_diff (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ invRiemannZeta s := by
  by_cases hs1 : s = 1
  · subst s
    exact hasDerivAt_invRiemannZeta_one.differentiableAt
  · refine ((differentiableAt_riemannZeta hs1).inv
      (zeta_ne_zero_rh hRH hs hs1)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
    simp [invRiemannZeta, hw]

private lemma norm_pole_kernel (s : ℂ) (hs : 0 < |s.im|) :
    ‖(s * (s + 1))⁻¹‖ ≤ |s.im| ^ (-2 : ℝ) := by
  rw [norm_inv, norm_mul, Real.rpow_neg (abs_nonneg _), Real.rpow_two]
  apply inv_anti₀ (by positivity)
  have h := abs_im_le_norm (s + 1)
  rw [add_im, one_im, add_zero] at h
  rw [sq]
  exact mul_le_mul (abs_im_le_norm _) h (abs_nonneg _) (norm_nonneg _)

private lemma gcd_coeff_summable (k : ℕ) :
    LSeriesSummable (fun n => ((gcdSumMean n ^ k : ℝ) : ℂ)) ((k : ℝ) + 2 : ℝ) := by
  let a := fun n : ℕ => ((gcdSumMean n ^ k : ℝ) : ℂ)
  have ha : ∃ C : ℝ, ∀ n ≠ 0, ‖a n‖ ≤ C * (n : ℝ) ^ (k : ℝ) := by
    refine ⟨1, fun n hn => ?_⟩
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnonneg : 0 ≤ gcdSumMean n := by
      unfold gcdSumMean
      positivity
    dsimp only [a]
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hnonneg _), one_mul,
      Real.rpow_natCast]
    apply pow_le_pow_left₀ hnonneg _ _
    unfold gcdSumMean
    apply (div_le_iff₀ hn0).2
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 n, (n : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact_mod_cast Nat.gcd_le_right j (Nat.pos_of_ne_zero hn)
      _ = (n : ℝ) * n := by simp
  have h := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ha
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re (h.trans_lt ?_)
  simp only [ofReal_re]
  exact_mod_cast (show (k : ℝ) + 1 < (k : ℝ) + (2 : ℕ) by norm_num)

private lemma integrated_gcd_pow_asymptotic (hRH : RiemannHypothesis) (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : ℝ[X], ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 ≤ T →
      |∫ u in (1 : ℝ)..T, (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, gcdSumMean n ^ k) -
        u * P.eval (Real.log u)| ≤ D * T ^ (3 / 2 - 1 / (2 : ℝ) ^ (k + 1)) := by
  let m : ℕ := 2 ^ k
  let e : ℕ := 4 ^ k - 3 ^ k - (2 ^ k).choose 2
  let b : ℝ := k + 2
  -- On the left edge, the functional equation makes the m-th zeta power grow like a square root,
  -- up to the small powers from the Riemann hypothesis.
  let σ : ℝ := 1 / 2 - 1 / (2 * m)
  have hm : 4 ≤ m := by exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hδ : 0 < (1 : ℝ) / (2 * m) := by positivity
  have hδ' : (1 : ℝ) / (2 * m) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hσ : 1 / 3 < σ := by dsimp [σ]; linarith
  have hσ2 : σ < 1 / 2 := by dsimp [σ]; linarith
  have hb : 1 < b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let ε : ℝ := 1 / (4 * (m + e + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨g, h, hg, hh, hfac⟩ := LSeries_gcdSumMean_pow_eq_riemannZeta_pow_mul k
  let H := fun s : ℂ => riemannZeta₁ s ^ m * LSeries h s * invRiemannZeta (2 * s) ^ e /
    (s * (s + 1))
  let L := fun s : ℂ => riemannZeta s ^ m * LSeries h s * invRiemannZeta (2 * s) ^ e
  have hH : AnalyticOnNhd ℂ H {s : ℂ | (1 : ℝ) / 3 < s.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
    intro s hs
    have hs3 : (1 : ℝ) / 3 < s.re := hs
    have hLh := LSeries_analyticOnNhd h s (by
      refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
        (fun x hx => hh x (by simpa using hx))) ?_
      exact_mod_cast (by simpa [one_div] using hs3 : (3 : ℝ)⁻¹ < s.re))
    have hi : DifferentiableAt ℂ (fun z : ℂ => invRiemannZeta (2 * z)) s := by
      refine (invZeta_diff hRH (s := 2 * s) (by simp; linarith)).comp s ?_
      fun_prop
    have hs₀ : s * (s + 1) ≠ 0 := by
      apply mul_ne_zero
      · intro he
        simp [he] at hs3
        linarith
      · intro he
        have h' := congrArg re he
        simp at h'
        linarith
    exact (((differentiable_riemannZeta₁.differentiableAt.pow m).mul hLh.differentiableAt).mul
      (hi.pow e) |>.div (by fun_prop) hs₀).differentiableWithinAt
  have hH_eq {s : ℂ} (hs : s ≠ 1) :
      H s / (s - 1) ^ m = L s * (s * (s + 1))⁻¹ := by
    dsimp [H, L]
    rw [riemannZeta_eq_inv_sub_mul hs, mul_pow, inv_pow]
    ring
  let a := fun n : ℕ => ((gcdSumMean n ^ k : ℝ) : ℂ)
  have habs : LSeriesSummable a (b : ℂ) := gcd_coeff_summable k
  have hright_eq (t : ℝ) : L (verticalPoint b t) = LSeries a (verticalPoint b t) := by
    let s := verticalPoint b t
    have hs : 1 < s.re := by simpa [s] using hb
    obtain ⟨h₁, h₂⟩ := hfac s hs
    have h2s : (2 * s : ℂ) ≠ 1 := by
      intro he
      have h' := congrArg re he
      simp at h'
      linarith
    have hζ : riemannZeta (2 * s) ≠ 0 := zeta_ne_zero_rh hRH (by simp; linarith) h2s
    change L s = LSeries a s
    simp only [L, invRiemannZeta, ite_eq_right h2s]
    rw [h₁, ← h₂, inv_pow]
    field_simp [pow_ne_zero e hζ]
    dsimp [m, e]
    ring
  let B := ∑' n, ‖LSeries.term h (σ : ℂ) n‖
  have hB : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  have hhbound {s : ℂ} (hs : σ ≤ s.re) : ‖LSeries h s‖ ≤ B :=
    norm_LSeries_bound _ (hh _ (by simpa using hσ)) hs
  obtain ⟨K, tK, hK, hleft⟩ := zeta_left_of_rh hRH (by linarith : 0 < σ) hσ2.le hε
  obtain ⟨J, tJ, hJ⟩ := inv_zeta_le_rpow_of_riemannHypothesis hRH (2 * σ)
    (by dsimp [σ]; linarith) (by linarith) ε hε
  let D := max 1 (max tK tJ)
  have hL_left (t : ℝ) (ht : D ≤ |t|) :
      ‖L (verticalPoint σ t)‖ ≤ (K ^ m * B * (max J 0 * (2 : ℝ) ^ ε) ^ e) *
        |t| ^ (3 / 4 : ℝ) := by
    let s := verticalPoint σ t
    have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
    have ht0 : 0 < |t| := zero_lt_one.trans_le ht1
    have htK := (le_max_left tK tJ).trans ((le_max_right _ _).trans ht)
    have htJ := (le_max_right tK tJ).trans ((le_max_right _ _).trans ht)
    have hw : (2 * s : ℂ) = verticalPoint (2 * σ) (2 * t) := by
      apply Complex.ext <;> simp [s]
    have hw1 : (2 * s : ℂ) ≠ 1 := by
      intro he
      have h' : 2 * t = 0 := by
        simpa only [hw, verticalPoint_im, one_im] using congrArg im he
      have ht' : t = 0 := by linarith
      norm_num [ht'] at ht1
    have hJ' : ‖invRiemannZeta (2 * s)‖ ≤ (max J 0 * (2 : ℝ) ^ ε) * |t| ^ ε := by
      have h2 : tJ ≤ |2 * t| := by rw [abs_mul, abs_two]; linarith
      have h := hJ (2 * t) h2
      rw [invRiemannZeta, ite_eq_right hw1, hw]
      rw [abs_mul, abs_two, Real.mul_rpow (by norm_num) (abs_nonneg _)] at h
      exact h.trans (by rw [mul_assoc]; gcongr; exact le_max_left _ _)
    have hκ : (m : ℝ) * (1 / 2 - σ + ε) + (e : ℝ) * ε ≤ 3 / 4 := by
      have h1 : (m : ℝ) * (1 / 2 - σ) = 1 / 2 := by
        dsimp [σ]
        field_simp
        ring
      have h2 : ((m : ℝ) + e) * ε ≤ 1 / 4 := by
        dsimp [ε]
        field_simp
        linarith
      nlinarith
    change ‖L s‖ ≤ _
    dsimp only [L]
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ (K * |t| ^ (1 / 2 - σ + ε)) ^ m * B *
          (((max J 0 * (2 : ℝ) ^ ε) * |t| ^ ε) ^ e) := by
        gcongr
        · exact hleft t htK
        · exact hhbound (by simp [s])
      _ = (K ^ m * B * (max J 0 * (2 : ℝ) ^ ε) ^ e) *
          |t| ^ ((m : ℝ) * (1 / 2 - σ + ε) + (e : ℝ) * ε) := by
        simp only [mul_pow, ← Real.rpow_mul_natCast (abs_nonneg t)]
        rw [Real.rpow_add ht0]
        rw [mul_comm (1 / 2 - σ + ε) (m : ℝ), mul_comm ε (e : ℝ)]
        ring
      _ ≤ _ := by gcongr
  let B' := ∑' n, ‖LSeries.term a (b : ℂ) n‖
  have hB' : 0 ≤ B' := tsum_nonneg (fun _ => norm_nonneg _)
  let C' := max (K ^ m * B * (max J 0 * (2 : ℝ) ^ ε) ^ e) B'
  have hedges : ∀ x ∈ ({σ, b} : Set ℝ), ∀ t, D ≤ |t| →
      ‖H (verticalPoint x t) / (verticalPoint x t - 1) ^ m‖ ≤
        C' * |t| ^ (-(5 / 4 : ℝ)) := by
    intro x hx t ht
    let z := verticalPoint x t
    have ht' : 1 ≤ |t| := (le_max_left _ _).trans ht
    have ht0 : 0 < |t| := zero_lt_one.trans_le ht'
    have hz : z ≠ 1 := by
      intro he
      have h' : t = 0 := by simpa [z] using congrArg im he
      norm_num [h'] at ht'
    have hL : ‖L z‖ ≤ C' * |t| ^ (3 / 4 : ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact (hL_left _ ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · rw [show L z = LSeries a z from hright_eq t]
        exact (norm_LSeries_bound a habs (by simp [z])).trans
          ((le_max_right _ _).trans (le_mul_of_one_le_right (hB'.trans (le_max_right _ _))
            (Real.one_le_rpow ht' (by norm_num))))
    rw [hH_eq hz, norm_mul]
    calc
      _ ≤ (C' * |t| ^ (3 / 4 : ℝ)) * |t| ^ (-2 : ℝ) :=
        mul_le_mul hL (by simpa [z] using norm_pole_kernel z (by simpa [z] using ht0))
          (norm_nonneg _) (by positivity : 0 ≤ C' * _)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add ht0]; norm_num
  obtain ⟨J₀, A, hJ₀, hA, hinv⟩ := invZeta_strip_growth hRH (a := 2 * σ)
    (by dsimp [σ]; linarith) (by linarith) (2 * b)
  obtain ⟨K₀, P, hK₀, hP, hzeta⟩ := exists_norm_riemannZeta_le_rpow
    (σ₀ := σ) (by linarith) b
  have hpoly : ∀ x ∈ Icc σ b, ∀ t, (4 : ℝ) ≤ |t| →
      ‖H (verticalPoint x t)‖ ≤
        (((b + 2) * K₀) ^ m * B * (J₀ * (2 : ℝ) ^ A) ^ e) *
          |t| ^ ((m : ℝ) * (1 + P) + (e : ℝ) * A) := by
    intro x hx t ht
    let s := verticalPoint x t
    have ht0 : 0 < |t| := by linarith
    have ht1 : 1 ≤ |t| := by linarith
    have hs1 : s ≠ 1 := by
      intro he
      have ht' : t = 0 := by simpa [s] using congrArg im he
      norm_num [ht'] at ht
    have hs₂ : ‖s - 1‖ ≤ (b + 2) * |t| := by
      refine (norm_le_abs_re_add_abs_im (s - 1)).trans ?_
      simp only [s, sub_re, one_re, sub_im, one_im, sub_zero, verticalPoint_re, verticalPoint_im]
      have hh : |x - 1| ≤ b + 1 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      nlinarith [mul_nonneg (by linarith : 0 ≤ b + 1) (sub_nonneg.mpr ht1)]
    have hζ : ‖riemannZeta₁ s‖ ≤ ((b + 2) * K₀) * |t| ^ (1 + P) := by
      have he : riemannZeta₁ s = (s - 1) * riemannZeta s := by
        rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1),
          one_mul]
      rw [he, norm_mul]
      calc
        _ ≤ ((b + 2) * |t|) * (K₀ * |t| ^ P) := by
          gcongr
          simpa only [s, verticalPoint_im] using hzeta s (by simpa [s] using hx.1)
            (by simpa [s] using hx.2) (by simpa [s] using ht1)
        _ = _ := by rw [Real.rpow_add ht0, Real.rpow_one]; ring
    have hinv' : ‖invRiemannZeta (2 * s)‖ ≤ (J₀ * (2 : ℝ) ^ A) * |t| ^ A := by
      have h := hinv (2 * s) (by simp [s]; linarith [hx.1]) (by simp [s]; linarith [hx.2])
        (by simp [s, abs_mul]; linarith)
      simpa [s, abs_mul, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg t), mul_assoc]
        using h
    have hker : ‖(s * (s + 1))⁻¹‖ ≤ 1 := by
      exact (norm_pole_kernel s (by simpa [s] using ht0)).trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by simpa [s] using ht1) (by norm_num))
    change ‖H s‖ ≤ _
    simp only [H, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      _ ≤ (((b + 2) * K₀) * |t| ^ (1 + P)) ^ m * B *
          ((J₀ * (2 : ℝ) ^ A) * |t| ^ A) ^ e * 1 := by
        gcongr
        exact hhbound (by simpa [s] using hx.1)
      _ = _ := by
        simp only [mul_one, mul_pow, ← Real.rpow_mul_natCast (abs_nonneg t)]
        rw [Real.rpow_add ht0]
        rw [mul_comm (1 + P) (m : ℝ), mul_comm A (e : ℝ)]
        ring
  obtain ⟨C, T₀, hC⟩ := edge_bound_to_strip hσ (by linarith) (by linarith) hb hH m
    (by positivity : 0 ≤ (m : ℝ) * (1 + P) + (e : ℝ) * A) hpoly hedges
  have hm' : m - 1 + 1 = m := by omega
  obtain ⟨Q, C₁, hC₁, hQ⟩ := integrated_error_of_pole
    hσ (by linarith) (by linarith) hb (m - 1) hH habs
    (fun t => by
      rw [hm', hH_eq (by
        intro he
        have h' := congrArg re he
        simp at h'
        linarith), hright_eq, div_eq_mul_inv])
    (by norm_num : -(5 / 4 : ℝ) < -1) (by simpa only [hm'] using hC)
  refine ⟨Q, C₁, hC₁, fun T hT => (hQ T hT).trans_eq ?_⟩
  congr 2
  dsimp [σ, m]
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm ((2 : ℝ) ^ k) 2]
  ring

private lemma eta_threshold_nonneg (k : ℕ) :
    0 ≤ ((4 : ℝ) ^ k - 3 ^ k - ((2 ^ k).choose 2 : ℕ)) / 2 ^ k +
      1 / 2 ^ (k + 1) + 1 := by
  have hmid : 2 * (3 : ℝ) ^ k ≤ (2 : ℝ) ^ k + (4 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hpow : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by
        gcongr
        norm_num
      simp only [pow_succ]
      linarith
  let n : ℕ := 2 ^ k
  have hn : 1 ≤ n := Nat.one_le_two_pow
  have hchoose : (n.choose 2 : ℝ) * 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have h : n.choose 2 * 2 ≤ n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_le_self _ _
    have h' : (n.choose 2 : ℝ) * 2 ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
    simpa [Nat.cast_sub hn] using h'
  have he : (n : ℝ) * n = (4 : ℝ) ^ k := by
    simp [n, ← mul_pow]
    norm_num
  have hn' : (n : ℝ) = (2 : ℝ) ^ k := by simp [n]
  have h₀ : 0 ≤ (4 : ℝ) ^ k - 3 ^ k - (n.choose 2 : ℝ) := by
    rw [mul_sub, mul_one, he, hn'] at hchoose
    linarith
  exact add_nonneg (add_nonneg (div_nonneg h₀ (by positivity)) (by positivity)) zero_le_one

/-- **Integral of the error term for gcd-sum moments under RH.** Let
$A(n) = \frac{1}{n} \sum_{m=1}^{n} \gcd(m, n)$ be the mean gcd-sum function. Assume the Riemann
Hypothesis and let $k \ge 2$ be an integer. Then there is a real polynomial $P$ with the following
property. Write $E(u) = \sum_{1 \le n \le u} A(n)^k - u P(\log u)$ for real $u$. For every real
$\eta$ with $\frac{1}{2^k}\left(4^k - 3^k - \binom{2^k}{2}\right) + \frac{1}{2^{k+1}} + 1 \le \eta$
there are real constants $C$ and $T_0$ such that for all real $T \ge T_0$,
$$\left|\int_1^T E(u) \, du\right| \le C \, T^{3/2 - 1/2^{k+1}}
\exp\left(\frac{\eta \log T}{\log \log T}\right).$$

As of 7 December 2026, this statement is not proved here. Its hypothesis, Mathlib's
`RiemannHypothesis`, has a Lean proof outside this library (the theorem `riemannHypothesis` of
Levent Alpöge's Lean library of 20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here).

Source: Isao Kiuchi and Yuki Tsuruta, *Mean Square Estimates for GCD-Sum Functions*, INTEGERS 25
(2025), Article A53, Corollary 1 (`integers-2025-A53-cor-1`); L. Alpöge, Lean library of 20 November
2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean
proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026),
Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis,
joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
public theorem gcdSumMean_pow_error_integral_le (hRH : RiemannHypothesis) (k : ℕ)
    (hk : 2 ≤ k) :
    ∃ P : ℝ[X], ∀ η : ℝ,
      ((4 : ℝ) ^ k - 3 ^ k - ((2 ^ k).choose 2 : ℕ)) / 2 ^ k + 1 / 2 ^ (k + 1) + 1 ≤ η →
      ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        |∫ u in (1 : ℝ)..T,
            (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, gcdSumMean n ^ k - u * P.eval (Real.log u))| ≤
          C * T ^ (3 / 2 - 1 / (2 : ℝ) ^ (k + 1)) *
            Real.exp (η * Real.log T / Real.log (Real.log T)) := by
  obtain ⟨P, D, hD, hP⟩ := integrated_gcd_pow_asymptotic hRH k hk
  refine ⟨P, fun η hη => ⟨D, Real.exp (Real.exp 1), fun T hT => ?_⟩⟩
  have hT₁ : 1 < T := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans_le hT
  have hlog : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans hT₁)).mpr
      ((Real.exp_le_exp.mpr (Real.one_le_exp zero_le_one)).trans hT)
  have hη₀ : 0 ≤ η := (eta_threshold_nonneg k).trans hη
  refine (hP T hT₁.le).trans ?_
  apply le_mul_of_one_le_right (by positivity)
  exact Real.one_le_exp (div_nonneg (mul_nonneg hη₀ (zero_le_one.trans hlog))
    (Real.log_nonneg hlog))

end MetaMathlibExt
