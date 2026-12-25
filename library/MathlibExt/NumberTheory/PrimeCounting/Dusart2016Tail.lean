/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.Analysis.Complex.RectilinearCycle
import MathlibExt.Analysis.MellinInversePowerOfLinear
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry1Powersum
import MathlibExt.NumberTheory.PrimeCounting.PsiSubThetaExplicit
import MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion

/-!
# Dusart's bound for `ϑ` and `ψ` from a zero-free region

With `R = 5.69693` and `X = √((log x)/R)`, a zero-free region
`Re s ≥ 1 - 1/(R log|Im s|)` for `|Im s| ≥ 2π` gives
`max(|ϑ(x) - x|, |ψ(x) - x|) < x √(8/π) X^{1/2} e^{-X}` for `x ≥ exp(R max(8.36, 8/R)²)`.

## Main result

* `MetaMathlibExt.dusart2016_tail_theorem`.

## Auxiliary objects

* `MetaMathlibExt.Dusart2016Tail.psi2`: the second Riesz mean `∑_{n ≤ x} Λ(n) (x - n)² / 2`.
* `MetaMathlibExt.Dusart2016Tail.zeroSum2`: the sum `∑_ρ m_ρ x^{ρ+2} / (ρ (ρ+1) (ρ+2))` over the
  zeros `ρ` of `ζ` in the open critical strip, counted with multiplicity `m_ρ`.
-/

@[expose] public section

namespace MetaMathlibExt

namespace Dusart2016Tail

open Real ArithmeticFunction

/-- The constant `R = 5.69693` of the zero-free region. -/
private noncomputable abbrev R : ℝ := 5.69693

/-- `X(x) = √((log x)/R)`. -/
private noncomputable def bigX (x : ℝ) : ℝ := Real.sqrt (Real.log x / R)

/-- The smoothing width `δ(x) = √(2 X/π) e^{-X}` with `X = X(x)`. -/
private noncomputable def delta (x : ℝ) : ℝ :=
  Real.sqrt (2 * bigX x / Real.pi) * Real.exp (-bigX x)

/-- The second Riesz mean `ψ₂(x) = ∑_{n ≤ x} Λ(n) (x - n)² / 2` of the von Mangoldt
function. -/
private noncomputable def psi2 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, Λ n * (x - n) ^ 2 / 2

/-- The zeros of the Riemann zeta function in the open critical strip `0 < Re s < 1`. -/
private def nontrivialZeros : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- The sum `∑_ρ m_ρ x^{ρ+2} / (ρ (ρ+1) (ρ+2))` over the zeros `ρ` of `ζ` in the open critical
strip, each counted with its multiplicity `m_ρ`. -/
private noncomputable def zeroSum2 (x : ℝ) : ℂ :=
  ∑' ρ : nontrivialZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
    (x : ℂ) ^ ((ρ : ℂ) + 2) / ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))

/-- The weight `max(u, 0)² / 2`. -/
private noncomputable def rieszWeight (u : ℝ) : ℝ := max u 0 ^ 2 / 2

private lemma rieszWeight_secondDiff_mem (u : ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ rieszWeight (u + 2 * h) - 2 * rieszWeight (u + h) + rieszWeight u ∧
      rieszWeight (u + 2 * h) - 2 * rieszWeight (u + h) + rieszWeight u ≤ h ^ 2 := by
  unfold rieszWeight
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu, max_eq_left (by linarith), max_eq_left (by linarith)]
    constructor <;> nlinarith
  · rw [max_eq_right hu]
    rcases le_total 0 (u + h) with hu1 | hu1
    · rw [max_eq_left hu1, max_eq_left (by linarith)]
      constructor <;> nlinarith
    · rw [max_eq_right hu1]
      rcases le_total 0 (u + 2 * h) with hu2 | hu2
      · rw [max_eq_left hu2]
        constructor <;> nlinarith
      · rw [max_eq_right hu2]
        constructor <;> nlinarith

private lemma rieszWeight_secondDiff_of_nonneg {u h : ℝ} (hu : 0 ≤ u) (hh : 0 < h) :
    rieszWeight (u + 2 * h) - 2 * rieszWeight (u + h) + rieszWeight u = h ^ 2 := by
  unfold rieszWeight
  rw [max_eq_left hu, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

private lemma psi2_eq_sum_Icc {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    psi2 x = ∑ n ∈ Finset.Icc 0 N, Λ n * rieszWeight (x - n) := by
  unfold psi2
  calc ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, Λ n * (x - n) ^ 2 / 2
      = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, Λ n * rieszWeight (x - n) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn' : (n : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx)
        rw [rieszWeight, max_eq_left (by linarith)]
        ring
    _ = _ := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun n hn hn' => ?_
        have hlt : x < n := Nat.lt_of_floor_lt (by
          simp only [Finset.mem_Icc, zero_le, true_and, not_le] at hn'
          exact hn')
        rw [rieszWeight, max_eq_right (by linarith)]
        ring

/-- The second forward difference of `ψ₂` with step `h > 0` lies between `h² ψ(x)` and
`h² ψ(x + 2h)`. -/
private theorem psi2_secondDiff_mem {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    h ^ 2 * Chebyshev.psi x ≤ psi2 (x + 2 * h) - 2 * psi2 (x + h) + psi2 x ∧
      psi2 (x + 2 * h) - 2 * psi2 (x + h) + psi2 x ≤ h ^ 2 * Chebyshev.psi (x + 2 * h) := by
  set N := ⌊x + 2 * h⌋₊ with hN
  have hD : psi2 (x + 2 * h) - 2 * psi2 (x + h) + psi2 x =
      ∑ n ∈ Finset.Icc 0 N, Λ n * (rieszWeight ((x - n) + 2 * h) -
        2 * rieszWeight ((x - n) + h) + rieszWeight (x - n)) := by
    rw [psi2_eq_sum_Icc (by linarith) le_rfl,
      psi2_eq_sum_Icc (x := x + h) (by linarith)
        (Nat.floor_mono (show x + h ≤ x + 2 * h by linarith)),
      psi2_eq_sum_Icc hx (Nat.floor_mono (show x ≤ x + 2 * h by linarith)), Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show x + 2 * h - n = (x - n) + 2 * h by ring, show x + h - n = (x - n) + h by ring]
    ring
  rw [hD, Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Finset.mul_sum, Finset.mul_sum]
  constructor
  · calc ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, h ^ 2 * Λ n
        = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, Λ n * (rieszWeight ((x - n) + 2 * h) -
            2 * rieszWeight ((x - n) + h) + rieszWeight (x - n)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn' : (n : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx)
          rw [rieszWeight_secondDiff_of_nonneg (by linarith) hh]
          ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.floor_mono (show x ≤ x + 2 * h by linarith)))
          fun n _ _ => mul_nonneg vonMangoldt_nonneg (rieszWeight_secondDiff_mem _ hh).1
  · refine Finset.sum_le_sum fun n _ => ?_
    rw [mul_comm (h ^ 2)]
    exact mul_le_mul_of_nonneg_left (rieszWeight_secondDiff_mem _ hh).2 vonMangoldt_nonneg

private lemma hasDerivAt_ofReal_cpow_of_pos {u : ℝ} (hu : 0 < u) (c : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ c) (c * (u : ℂ) ^ (c - 1)) u := by
  have h := (hasDerivAt_id (u : ℂ)).cpow_const (c := c) (Complex.ofReal_mem_slitPlane.mpr hu)
  simpa using h.comp_ofReal

/-- **Second differences of `u ↦ u^{ρ+2}`.** For `y, h > 0` and `Re ρ ≥ 0`,
`‖(y+2h)^{ρ+2} - 2 (y+h)^{ρ+2} + y^{ρ+2}‖ ≤ ‖(ρ+1)(ρ+2)‖ h² (y+2h)^{Re ρ}`. -/
private theorem norm_cpow_secondDiff_le {y h : ℝ} (hy : 0 < y) (hh : 0 < h)
    {ρ : ℂ} (hρ : 0 ≤ ρ.re) :
    ‖((y + 2 * h : ℝ) : ℂ) ^ (ρ + 2) - 2 * ((y + h : ℝ) : ℂ) ^ (ρ + 2) + (y : ℂ) ^ (ρ + 2)‖ ≤
      ‖(ρ + 1) * (ρ + 2)‖ * h ^ 2 * (y + 2 * h) ^ ρ.re := by
  set K := ‖(ρ + 1) * (ρ + 2)‖ * (y + 2 * h) ^ ρ.re with hK
  have hF2 : ∀ u ∈ Set.Icc y (y + 2 * h),
      ‖(ρ + 2) * ((ρ + 2 - 1) * (u : ℂ) ^ (ρ + 2 - 1 - 1))‖ ≤ K := by
    intro u hu
    have hu0 : 0 < u := hy.trans_le hu.1
    rw [show ρ + 2 - 1 - 1 = ρ by ring, show ρ + 2 - 1 = ρ + 1 by ring, ← mul_assoc, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hu0, mul_comm (ρ + 2)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le hu.2 hρ) (norm_nonneg _)
  have hD1 : ∀ u ∈ Set.Icc y (y + h), ‖(ρ + 2) * ((u + h : ℝ) : ℂ) ^ (ρ + 2 - 1) -
      (ρ + 2) * (u : ℂ) ^ (ρ + 2 - 1)‖ ≤ K * h := by
    intro u hu
    have hu0 : 0 < u := hy.trans_le hu.1
    have key := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t : ℝ => (ρ + 2) * (t : ℂ) ^ (ρ + 2 - 1))
      (f' := fun t => (ρ + 2) * ((ρ + 2 - 1) * (t : ℂ) ^ (ρ + 2 - 1 - 1)))
      (a := u) (b := u + h) (C := K) (fun t ht => ?_) (fun t ht => ?_) (u + h)
      ⟨by linarith, le_rfl⟩
    · simpa only [add_sub_cancel_left] using key
    · have ht0 : 0 < t := hu0.trans_le ht.1
      exact ((hasDerivAt_ofReal_cpow_of_pos ht0 (ρ + 2 - 1)).const_mul (ρ + 2)).hasDerivWithinAt
    · exact hF2 t ⟨by linarith [hu.1, ht.1], by linarith [hu.2, ht.2]⟩
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => ((t + h : ℝ) : ℂ) ^ (ρ + 2) - (t : ℂ) ^ (ρ + 2))
    (f' := fun t => (ρ + 2) * ((t + h : ℝ) : ℂ) ^ (ρ + 2 - 1) - (ρ + 2) * (t : ℂ) ^ (ρ + 2 - 1))
    (a := y) (b := y + h) (C := K * h) (fun t ht => ?_) (fun t ht => ?_) (y + h)
    ⟨by linarith, le_rfl⟩
  · beta_reduce at key
    have e : (((y + h + h : ℝ) : ℂ) ^ (ρ + 2) - ((y + h : ℝ) : ℂ) ^ (ρ + 2)) -
        (((y + h : ℝ) : ℂ) ^ (ρ + 2) - (y : ℂ) ^ (ρ + 2)) =
        ((y + 2 * h : ℝ) : ℂ) ^ (ρ + 2) - 2 * ((y + h : ℝ) : ℂ) ^ (ρ + 2) + (y : ℂ) ^ (ρ + 2) := by
      rw [show y + h + h = y + 2 * h by ring]
      ring
    rw [← e]
    calc _ ≤ K * h * (y + h - y) := key
      _ = _ := by rw [hK]; ring
  · have ht0 : 0 < t := hy.trans_le ht.1
    have h1 := hasDerivAt_ofReal_cpow_of_pos (show 0 < t + h by linarith) (ρ + 2)
    have h2 := hasDerivAt_ofReal_cpow_of_pos ht0 (ρ + 2)
    have h1' : HasDerivAt (fun s : ℝ => ((s + h : ℝ) : ℂ) ^ (ρ + 2))
        ((ρ + 2) * ((t + h : ℝ) : ℂ) ^ (ρ + 2 - 1)) t :=
      HasDerivAt.comp_add_const t h h1
    exact (h1'.sub h2).hasDerivWithinAt
  · exact hD1 t ⟨ht.1, ht.2.le⟩

section RieszKernel

open Complex Set MeasureTheory

/-- The kernel `max(1 - t, 0)² / 2` of the second Riesz mean. -/
private noncomputable def rieszKernel2 (t : ℝ) : ℂ := ((max (1 - t) 0 ^ 2 / 2 : ℝ) : ℂ)

private lemma rieszKernel2_eqOn :
    EqOn rieszKernel2 (fun t => (1 / 2 : ℂ) •
      ((indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (0 : ℂ)) t -
        (2 : ℂ) • indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) +
        indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (2 : ℂ)) t)) (Ioi 0) := by
  intro t ht
  simp only [rieszKernel2, smul_eq_mul]
  by_cases h1 : t ≤ 1
  · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    rw [indicator_of_mem hmem, indicator_of_mem hmem, indicator_of_mem hmem,
      max_eq_left (by linarith), cpow_zero, cpow_one,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
    push_cast
    ring
  · have hmem : t ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    rw [indicator_of_notMem hmem, indicator_of_notMem hmem, indicator_of_notMem hmem,
      max_eq_right (by linarith)]
    simp

/-- **Mellin transform of the Riesz kernel.** For `Re s > 0`, the Mellin transform of
`max(1 - t, 0)² / 2` is `1 / (s (s+1) (s+2))`. -/
private theorem hasMellin_rieszKernel2 {s : ℂ} (hs : 0 < s.re) :
    HasMellin rieszKernel2 s (1 / (s * (s + 1) * (s + 2))) := by
  have h0 := hasMellin_cpow_Ioc 0 (s := s) (by simpa using hs)
  have h1 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
  have h2 := hasMellin_cpow_Ioc 2 (s := s) (by simp; linarith)
  have hA := hasMellin_sub h0.1 (h1.1.const_smul (2 : ℂ))
  have hB := hasMellin_add hA.1 h2.1
  have hC := hasMellin_const_smul hB.1 (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hs2 : s + 2 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hconv : MellinConvergent rieszKernel2 s := by
    have hC1 := hC.1
    unfold MellinConvergent at hC1 ⊢
    refine hC1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    beta_reduce
    rw [rieszKernel2_eqOn ht]
  refine ⟨hconv, ?_⟩
  have hval : mellin rieszKernel2 s = mellin (fun t => (1 / 2 : ℂ) • ((indicator (Ioc 0 1)
      (fun t : ℝ => (t : ℂ) ^ (0 : ℂ)) t - (2 : ℂ) • indicator (Ioc 0 1)
      (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) + indicator (Ioc 0 1)
      (fun t : ℝ => (t : ℂ) ^ (2 : ℂ)) t)) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    beta_reduce
    rw [rieszKernel2_eqOn ht]
  rw [hval, hC.2, hB.2, hA.2, mellin_const_smul, h0.2, h1.2, h2.2]
  simp only [smul_eq_mul, add_zero]
  field_simp
  ring

private lemma norm_le_norm_add_ofReal {ρ : ℂ} (h : 0 ≤ ρ.re) {c : ℝ} (hc : 0 ≤ c) :
    ‖ρ‖ ≤ ‖ρ + c‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  nlinarith

/-- For `Re s > 0`, `|1 / (s (s+1) (s+2))| ≤ |s|^{-3}`. -/
private theorem norm_one_div_mul_mul_le {s : ℂ} (hs : 0 < s.re) :
    ‖1 / (s * (s + 1) * (s + 2))‖ ≤ ‖(s ^ 3)⁻¹‖ := by
  have hn0 : 0 < ‖s‖ := norm_pos_iff.mpr (fun h => by simp [h] at hs)
  have h1 : ‖s‖ ≤ ‖s + 1‖ := by
    simpa using norm_le_norm_add_ofReal hs.le (c := 1) zero_le_one
  have h2 : ‖s‖ ≤ ‖s + 2‖ := by
    simpa using norm_le_norm_add_ofReal hs.le (c := 2) zero_le_two
  rw [one_div, norm_inv, norm_inv, norm_pow, norm_mul, norm_mul]
  refine inv_anti₀ (by positivity) ?_
  calc ‖s‖ ^ 3 = ‖s‖ * ‖s‖ * ‖s‖ := by ring
    _ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by gcongr

/-- For `σ > 0`, `t ↦ 1 / (s (s+1) (s+2))` with `s = σ + it` is integrable on `ℝ`. -/
private theorem verticalIntegrable_one_div_mul_mul {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ => 1 / (((σ : ℂ) + y * I) * ((σ : ℂ) + y * I + 1) *
      ((σ : ℂ) + y * I + 2))) := by
  have hint := MetaMathlibExt.MellinInversePowerOfLinear.integrable_inv_sub_pow_vertical
    (m := 3) (by norm_num) (a := 0) hσ
  refine hint.norm.mono' (by fun_prop : Measurable fun y : ℝ => 1 / (((σ : ℂ) + y * I) *
      ((σ : ℂ) + y * I + 1) * ((σ : ℂ) + y * I + 2))).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hs : 0 < ((σ : ℂ) + y * I).re := by simpa using hσ
  simpa using norm_one_div_mul_mul_le hs

/-- **Mellin inversion for the Riesz kernel.** For `σ > 0` and `x > 0`, the inverse Mellin
transform of `1 / (s (s+1) (s+2))` along `Re s = σ` is `max(1 - x, 0)² / 2`. -/
private theorem mellinInv_rieszKernel2 {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    mellinInv σ (fun s => 1 / (s * (s + 1) * (s + 2))) x = rieszKernel2 x := by
  have hre : ∀ y : ℝ, 0 < ((σ : ℂ) + y * I).re := fun y => by simpa using hσ
  have hline : ∀ y : ℝ, mellin rieszKernel2 (σ + y * I) =
      1 / (((σ : ℂ) + y * I) * ((σ : ℂ) + y * I + 1) * ((σ : ℂ) + y * I + 2)) :=
    fun y => (hasMellin_rieszKernel2 (hre y)).2
  have hVI : VerticalIntegrable (mellin rieszKernel2) σ := by
    unfold VerticalIntegrable
    simp only [hline]
    exact verticalIntegrable_one_div_mul_mul hσ
  have hconv : MellinConvergent rieszKernel2 σ :=
    (hasMellin_rieszKernel2 (by simpa using hσ)).1
  have hcont : ContinuousAt rieszKernel2 x := by
    unfold rieszKernel2
    fun_prop
  rw [← mellinInv_mellin_eq σ rieszKernel2 hx hconv hVI hcont]
  simp only [mellinInv, hline]

private lemma term_mul_eq {x : ℝ} (hx : 0 < x) (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    ((x⁻¹ : ℝ) : ℂ) ^ (-s) * LSeries.term (fun n => (Λ n : ℂ)) s n =
      (Λ n : ℂ) * (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) := by
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [LSeries.term, ite_eq_right hn, div_eq_mul_inv (n : ℝ) x, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hn' (inv_nonneg.mpr hx.le), Complex.cpow_neg ((n : ℝ) : ℂ),
    Complex.ofReal_natCast, div_eq_mul_inv]
  ring

/-- **Perron's formula for the second Riesz mean.** For `c > 1` and `x > 0`,
`ψ₂(x) = x² (1/2π) ∫ x^{c+it} L(Λ, c+it) / ((c+it)(c+it+1)(c+it+2)) dt`. -/
private theorem psi2_eq_mellinInv {c x : ℝ} (hc : 1 < c) (hx : 0 < x) :
    ((psi2 x : ℝ) : ℂ) = (x : ℂ) ^ 2 * mellinInv c
      (fun s => LSeries (fun n => (Λ n : ℂ)) s * (1 / (s * (s + 1) * (s + 2)))) x⁻¹ := by
  have hc0 : 0 < c := by linarith
  set K : ℂ → ℂ := fun s => 1 / (s * (s + 1) * (s + 2)) with hK
  have hKint : Integrable (fun y : ℝ => K ((c : ℂ) + y * I)) :=
    verticalIntegrable_one_div_mul_mul hc0
  set G : ℕ → ℝ → ℂ := fun n y => if n = 0 then 0 else
    (Λ n : ℂ) * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-((c : ℂ) + y * I)) * K ((c : ℂ) + y * I)) with hG
  -- pointwise expansion of the integrand
  have hpt : ∀ y : ℝ, ((x⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + y * I)) •
      (LSeries (fun n => (Λ n : ℂ)) ((c : ℂ) + y * I) * K ((c : ℂ) + y * I)) = ∑' n, G n y := by
    intro y
    rw [smul_eq_mul, LSeries, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hG, LSeries.term]
    · simp only [hG, ite_eq_right hn]
      rw [← mul_assoc, term_mul_eq hx _ hn]
      ring
  -- norms of the terms
  have hnormG : ∀ n y, ‖G n y‖ = (if n = 0 then 0 else Λ n * ((n : ℝ) / x) ^ (-c)) *
      ‖K ((c : ℂ) + y * I)‖ := by
    intro n y
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hG]
    · have hpos : 0 < (n : ℝ) / x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
      simp only [hG, ite_eq_right hn, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg vonMangoldt_nonneg, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
      ring
  have hint_n : ∀ n, Integrable (G n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hG]
    · simp only [hG, ite_eq_right hn]
      refine Integrable.const_mul ?_ _
      refine (hKint.norm.const_mul (((n : ℝ) / x) ^ (-c))).mono' (by fun_prop) ?_
      · exact ae_of_all _ fun y => by
          have hpos : 0 < (n : ℝ) / x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
          simp
  have hsumm : Summable (fun n => ∫ y, ‖G n y‖) := by
    simp_rw [hnormG]
    simp_rw [integral_const_mul]
    refine Summable.mul_right _ ?_
    have hL := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc)
    have hL' := hL.norm
    refine (hL'.mul_left (x ^ c)).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn, Complex.norm_real,
        Real.norm_of_nonneg vonMangoldt_nonneg, Complex.ofReal_re,
        Real.div_rpow (Nat.cast_nonneg n) hx.le, Real.rpow_neg (Nat.cast_nonneg n),
        Real.rpow_neg hx.le]
      field_simp
  have hswap := integral_tsum_of_summable_integral_norm hint_n hsumm
  -- the integral of each term
  have hGint : ∀ n, ∫ y, G n y = (2 * Real.pi : ℂ) * ((Λ n : ℂ) * rieszKernel2 ((n : ℝ) / x)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hG]
    · have hpos : 0 < (n : ℝ) / x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
      have hmi := mellinInv_rieszKernel2 hc0 hpos
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : ∫ y : ℝ, ((((n : ℝ) / x : ℝ) : ℂ) ^ (-((c : ℂ) + y * I)) * K ((c : ℂ) + y * I)) =
          (2 * Real.pi : ℂ) * rieszKernel2 ((n : ℝ) / x) := by
        rw [← hmi, mellinInv, Complex.real_smul]
        simp only [smul_eq_mul, hK]
        have h1 : (2 * Real.pi : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by
          push_cast
          field_simp
        rw [← mul_assoc, h1, one_mul]
      simp only [hG, ite_eq_right hn]
      rw [integral_const_mul, hI]
      ring
  -- assemble
  have hmain : mellinInv c (fun s => LSeries (fun n => (Λ n : ℂ)) s * K s) x⁻¹ =
      ∑' n, (Λ n : ℂ) * rieszKernel2 ((n : ℝ) / x) := by
    unfold mellinInv
    simp_rw [hpt]
    rw [← hswap]
    simp_rw [hGint]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [tsum_mul_left, Complex.real_smul]
    push_cast
    field_simp
  rw [hmain, tsum_eq_sum (s := Finset.Icc 0 ⌊x⌋₊)]
  · rw [psi2, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx.le)
    rw [rieszKernel2, max_eq_left (by rw [sub_nonneg, div_le_one hx]; exact hnx)]
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    push_cast
    field_simp
  · intro n hn
    have hnx : x < n := Nat.lt_of_floor_lt (by
      simp only [Finset.mem_Icc, zero_le, true_and, not_le] at hn
      exact hn)
    rw [rieszKernel2, max_eq_right (by rw [sub_nonpos, one_le_div hx]; exact hnx.le)]
    simp

end RieszKernel

section Residues

open Complex RectilinearRectangle Set Filter MeasureTheory
open scoped Topology Interval

private def Inside (r : RectilinearRectangle) (w : ℂ) : Prop :=
  r.first.re < w.re ∧ w.re < r.second.re ∧ r.first.im < w.im ∧ w.im < r.second.im

private lemma side_split {a b : ℝ} {p f g : ℂ → ℂ} {u : ℝ → ℂ} (hu : Continuous u)
    (hp : ∀ t ∈ [[a, b]], ContinuousAt p (u t))
    (hg : ∀ t ∈ [[a, b]], ContinuousAt g (u t))
    (he : ∀ t ∈ [[a, b]], f (u t) = g (u t) + p (u t)) :
    (∫ t in a..b, f (u t)) = (∫ t in a..b, g (u t)) + ∫ t in a..b, p (u t) := by
  have hc {q : ℂ → ℂ} (hq : ∀ t ∈ [[a, b]], ContinuousAt q (u t)) :
      ContinuousOn (fun t => q (u t)) [[a, b]] :=
    fun t ht => ((hq t ht).comp hu.continuousAt).continuousWithinAt
  rw [← intervalIntegral.integral_add (hc hg).intervalIntegrable (hc hp).intervalIntegrable]
  exact intervalIntegral.integral_congr he

private lemma boundary_split (r : RectilinearRectangle) {f g p : ℂ → ℂ}
    (h : ∀ z ∈ r.carrier, ¬ Inside r z →
      ContinuousAt p z ∧ ContinuousAt g z ∧ f z = g z + p z) :
    r.boundaryIntegral f = r.boundaryIntegral g + r.boundaryIntegral p := by
  have hs {a b : ℝ} {u : ℝ → ℂ} (hu : Continuous u)
      (he : ∀ t ∈ [[a, b]], u t ∈ r.carrier ∧ ¬ Inside r (u t)) :
      (∫ t in a..b, f (u t)) = (∫ t in a..b, g (u t)) + ∫ t in a..b, p (u t) := by
    have hd := fun t ht => h _ (he t ht).1 (he t ht).2
    exact side_split hu (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2.1)
      (fun t ht => (hd t ht).2.2)
  unfold boundaryIntegral
  rw [hs (u := fun t : ℝ => (t : ℂ) + r.first.im * I) (by fun_prop)
        (by intro t ht; simp [carrier, Rectangle, mem_reProdIm, Inside, ht]),
      hs (u := fun t : ℝ => (t : ℂ) + r.second.im * I) (by fun_prop)
        (by intro t ht; simp [carrier, Rectangle, mem_reProdIm, Inside, ht]),
      hs (u := fun t : ℝ => (r.second.re : ℂ) + t * I) (by fun_prop)
        (by intro t ht; simp [carrier, Rectangle, mem_reProdIm, Inside, ht]),
      hs (u := fun t : ℝ => (r.first.re : ℂ) + t * I) (by fun_prop)
        (by intro t ht; simp [carrier, Rectangle, mem_reProdIm, Inside, ht])]
  simp only [smul_add]
  abel

private lemma boundary_const_mul (r : RectilinearRectangle) (c : ℂ) (p : ℂ → ℂ) :
    r.boundaryIntegral (fun z => c * p z) = c * r.boundaryIntegral p := by
  simp only [boundaryIntegral, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

private def SimplePart (f : ℂ → ℂ) (w c : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ ∀ᶠ z in 𝓝[≠] w, f z = g z + c * (z - w)⁻¹

private lemma boundary_residues {a b u v : ℝ} (s : Finset ℂ) (c : ℂ → ℂ) (f : ℂ → ℂ)
    (hi : ∀ w ∈ s, Inside (ofBounds a b u v) w)
    (hd : ∀ z ∈ (ofBounds a b u v).carrier, z ∉ s → AnalyticAt ℂ f z)
    (hp : ∀ w ∈ s, SimplePart f w (c w)) :
    (ofBounds a b u v).boundaryIntegral f = 2 * Real.pi * I * ∑ w ∈ s, c w := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty, mul_zero]
    exact boundaryIntegral_eq_zero _ fun z hz =>
      (hd z hz (Finset.notMem_empty _)).differentiableAt.differentiableWithinAt
  | @insert w s hw ih =>
    let p := fun z : ℂ => c w * (z - w)⁻¹
    obtain ⟨q, hq, he⟩ := hp w (Finset.mem_insert_self ..)
    let g := Function.update (fun z => f z - p z) w (q w)
    have hg {z : ℂ} (hz : z ≠ w) : g z = f z - p z := Function.update_of_ne hz _ _
    have hpa {z : ℂ} (hz : z ≠ w) : AnalyticAt ℂ p z :=
      analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hz))
    have hiw := hi w (Finset.mem_insert_self ..)
    have his : ∀ z ∈ s, Inside (ofBounds a b u v) z :=
      fun z hz => hi z (Finset.mem_insert_of_mem hz)
    have hgd : ∀ z ∈ (ofBounds a b u v).carrier, z ∉ s → AnalyticAt ℂ g z := by
      intro z hz hzs
      by_cases hzw : z = w
      · subst z
        apply hq.congr
        rw [eventuallyEq_iff_exists_mem]
        obtain ⟨U, hU, h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
        refine ⟨U, hU, fun y hy => ?_⟩
        by_cases hyw : y = w
        · simp [hyw, g]
        rw [hg hyw, h ⟨hy, hyw⟩]
        exact (add_sub_cancel_right _ _).symm
      · apply ((hd z hz (by simp [hzw, hzs])).sub (hpa hzw)).congr
        filter_upwards [eventually_ne_nhds hzw] with y hy using (hg hy).symm
    have hgp : ∀ z ∈ s, SimplePart g z (c z) := by
      intro z hz
      obtain ⟨l, hl, heq⟩ := hp z (Finset.mem_insert_of_mem hz)
      have hzw : z ≠ w := ne_of_mem_of_not_mem hz hw
      refine ⟨fun y => l y - p y, hl.sub (hpa hzw), ?_⟩
      filter_upwards [heq, (eventually_ne_nhds hzw).filter_mono nhdsWithin_le_nhds] with y hy hyw
      rw [hg hyw, hy]; ring
    have hsplit : (ofBounds a b u v).boundaryIntegral f =
        (ofBounds a b u v).boundaryIntegral g + (ofBounds a b u v).boundaryIntegral p := by
      apply boundary_split
      intro z hz hn
      have hzw : z ≠ w := fun h => hn (h.symm ▸ hiw)
      exact ⟨(hpa hzw).continuousAt, (hgd z hz (fun h => hn (his _ h))).continuousAt,
        by rw [hg hzw, sub_add_cancel]⟩
    simp only [Inside, ofBounds_first_re, ofBounds_second_re, ofBounds_first_im,
      ofBounds_second_im] at hiw
    rw [hsplit, ih g his hgd hgp, Finset.sum_insert hw]
    unfold p
    rw [boundary_const_mul, boundaryIntegral_ofBounds_inv_sub_eq_two_pi_mul_I hiw.1 hiw.2.1
      hiw.2.2.1 hiw.2.2.2]
    ring

end Residues

section ZeroCount

open Complex

/-- For `Re s ≥ 2`, `|ζ(s) - 1| ≤ π²/6 - 1`. -/
private theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hnorm : ∀ n : ℕ, ‖f n‖ ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := by
    intro n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    simp only [hf]
    rw [hcast, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), one_div]
    gcongr
    calc ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ (2 : ℝ) := by norm_cast
      _ ≤ ((n : ℝ) + 1) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
  have hz2 := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_add, Nat.cast_ofNat] at hz2
  norm_num at hz2
  have hz1 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_add,
    Nat.cast_one] at hz1
  norm_num at hz1
  have hfs : Summable f := Summable.of_norm_bounded hz1.summable hnorm
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hfs.tsum_eq_zero_add]
  have hf0 : f 0 = 1 := by simp [hf]
  rw [hf0, add_sub_cancel_left]
  have htail : ∀ n : ℕ, ‖f (n + 1)‖ ≤ (((n : ℝ) + 2) ^ 2)⁻¹ := by
    intro n
    have := hnorm (n + 1)
    push_cast at this
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at this
    exact this
  have hts : Summable (fun n : ℕ => ‖f (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail hz2.summable
  calc ‖∑' n : ℕ, f (n + 1)‖ ≤ ∑' n : ℕ, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hts
    _ ≤ ∑' n : ℕ, (((n : ℝ) + 2) ^ 2)⁻¹ := hts.tsum_le_tsum htail hz2.summable
    _ = Real.pi ^ 2 / 6 - 1 := hz2.tsum_eq

/-- For `Re s ≥ 2`, `|ζ(s)| ≥ 1/3`. -/
private theorem one_third_le_norm_riemannZeta {s : ℂ} (hs : 2 ≤ s.re) :
    1 / 3 ≤ ‖riemannZeta s‖ := by
  have h := norm_riemannZeta_sub_one_le hs
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h2 : ‖(1 : ℂ)‖ ≤ ‖riemannZeta s‖ + ‖riemannZeta s - 1‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_add_norm_sub' (1 : ℂ) (riemannZeta s)
  rw [norm_one] at h2
  nlinarith


private lemma natCast_toNat_eq_untop₀ (e : ℕ∞) :
    ((e.toNat : ℕ) : ℤ) = (e.map (Nat.cast : ℕ → ℤ)).untop₀ := by
  cases e with
  | top => simp
  | coe n => simp

open Metric in
/-- **Zeros of `ζ` in unit windows.** There is `C` such that for every real `T` with `|T| ≥ 5`,
the zeros `ρ` of `ζ` with `0 < Re ρ < 1` and `|Im ρ - T| ≤ 1/2`, counted with multiplicity, number
at most `C log |T|`. -/
private theorem exists_sum_mult_le_log :
    ∃ C : ℝ, ∀ T : ℝ, 5 ≤ |T| → ∀ F : Finset ℂ,
      (∀ ρ ∈ F, 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - T| ≤ 1 / 2) →
        ∑ ρ ∈ F, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ C * Real.log |T| := by
  obtain ⟨C₀, hC₀, hgrow⟩ :=
    MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted.norm_riemannZeta_le
  have hlogq : 0 < Real.log (17 / 5 / (5 / 2)) := Real.log_pos (by norm_num)
  refine ⟨(Real.log 3 + Real.log (1 + 27 * C₀) + 3) / Real.log (17 / 5 / (5 / 2)),
    fun T hT F hF => ?_⟩
  set c : ℂ := 2 + T * I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcim : c.im = T := by simp [hc]
  -- analyticity on the big ball
  have hsub : closedBall c |(17 / 5 : ℝ)| ⊆ {1}ᶜ := by
    intro z hz h1
    rw [Set.mem_singleton_iff] at h1
    rw [mem_closedBall, h1, dist_comm, dist_eq_norm] at hz
    have := Complex.abs_im_le_norm (c - 1)
    simp only [Complex.sub_im, hcim, Complex.one_im, sub_zero] at this
    rw [abs_of_pos (by norm_num : (0:ℝ) < 17/5)] at hz
    linarith
  have han : AnalyticOnNhd ℂ riemannZeta (closedBall c |(17 / 5 : ℝ)|) :=
    analyticOn_riemannZeta.mono hsub
  have hc0 : riemannZeta c ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hcre]; norm_num)
  have hlow : 1 / 3 ≤ ‖riemannZeta c‖ := one_third_le_norm_riemannZeta (by rw [hcre])
  set M : ℝ := 1 + 27 * C₀ * |T| ^ 3 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 27 * C₀ * |T| ^ 3 := by positivity
    rw [hM]; linarith
  have hbound : ∀ z ∈ sphere c |(17 / 5 : ℝ)|, ‖riemannZeta z‖ ≤ M := by
    intro z hz
    rw [mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0:ℝ) < 17/5)] at hz
    have hre := Complex.abs_re_le_norm (z - c)
    have him := Complex.abs_im_le_norm (z - c)
    simp only [Complex.sub_re, Complex.sub_im, hcre, hcim] at hre him
    rw [hz] at hre him
    have hzre : -3 / 2 ≤ z.re := by linarith [neg_abs_le (z.re - 2)]
    have hzim : 1 ≤ |z.im| := by
      have := abs_sub_abs_le_abs_sub T z.im
      rw [abs_sub_comm] at this
      linarith
    have hznorm : ‖z‖ ≤ |T| + 6 := by
      have h1 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
      have h2 : ‖c‖ ≤ 2 + |T| := by
        rw [hc]
        refine (norm_add_le _ _).trans ?_
        simp
      linarith
    calc ‖riemannZeta z‖ ≤ C₀ * (‖z‖ + 2) ^ 3 := hgrow z hzre hzim
      _ ≤ C₀ * (3 * |T|) ^ 3 := by gcongr; linarith
      _ ≤ M := by rw [hM]; nlinarith [abs_nonneg T]
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 5 / 2) (R := 17 / 5) (M := M)
    (by norm_num) (by norm_num) hM1 han hc0 hbound
  -- the logarithmic bound
  have hT1 : 1 ≤ |T| := by linarith
  have hlogT : 1 ≤ Real.log |T| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hζpos : 0 < ‖riemannZeta c‖ := by linarith
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlogC : 0 ≤ Real.log (1 + 27 * C₀) := Real.log_nonneg (by linarith)
  have hlogM : Real.log (M / ‖riemannZeta c‖) ≤
      (Real.log 3 + Real.log (1 + 27 * C₀) + 3) * Real.log |T| := by
    have h1 : M / ‖riemannZeta c‖ ≤ 3 * ((1 + 27 * C₀) * |T| ^ 3) := by
      rw [div_le_iff₀ hζpos]
      have hT3 : 1 ≤ |T| ^ 3 := one_le_pow₀ hT1
      have : M ≤ (1 + 27 * C₀) * |T| ^ 3 := by rw [hM]; nlinarith
      nlinarith
    have h2 : Real.log (3 * ((1 + 27 * C₀) * |T| ^ 3)) =
        Real.log 3 + Real.log (1 + 27 * C₀) + 3 * Real.log |T| := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      push_cast
      ring
    calc Real.log (M / ‖riemannZeta c‖) ≤ Real.log (3 * ((1 + 27 * C₀) * |T| ^ 3)) :=
          Real.log_le_log (by positivity) h1
      _ = _ := h2
      _ ≤ _ := by nlinarith
  have hJ' : ((∑ᶠ u, MeromorphicOn.divisor riemannZeta (closedBall c |(5 / 2 : ℝ)|) u : ℤ) : ℝ) ≤
      (Real.log 3 + Real.log (1 + 27 * C₀) + 3) / Real.log (17 / 5 / (5 / 2)) *
        Real.log |T| := by
    refine hJ.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlogq]
    exact hlogM
  -- compare the sum over `F` with the divisor sum
  set D := MeromorphicOn.divisor riemannZeta (closedBall c |(5 / 2 : ℝ)|) with hD
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  have han' : AnalyticOnNhd ℂ riemannZeta (closedBall c |(5 / 2 : ℝ)|) :=
    han.mono (closedBall_subset_closedBall (by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 5/2), abs_of_pos (by norm_num : (0:ℝ) < 17/5)]
      norm_num))
  have hDnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg han' u
  have hmem : ∀ ρ ∈ F, ρ ∈ closedBall c |(5 / 2 : ℝ)| := by
    intro ρ hρ
    obtain ⟨h0, h1, hT'⟩ := hF ρ hρ
    rw [mem_closedBall, dist_eq_norm, abs_of_pos (by norm_num : (0:ℝ) < 5/2)]
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hcre, hcim]
    have : |ρ.im - T| ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
    rw [sq_abs] at this
    nlinarith
  have hval : ∀ ρ ∈ F, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℤ) = D ρ := by
    intro ρ hρ
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply han' (hmem ρ hρ), analyticOrderNatAt,
      natCast_toNat_eq_untop₀]
  calc ∑ ρ ∈ F, (analyticOrderNatAt riemannZeta ρ : ℝ) = ∑ ρ ∈ F, ((D ρ : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        rw [← hval ρ hρ]
        norm_cast
    _ ≤ ∑ ρ ∈ F ∪ hfin.toFinset, ((D ρ : ℤ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun u _ _ => by exact_mod_cast hDnn u
    _ = ((∑ᶠ u, D u : ℤ) : ℝ) := by
        rw [finsum_eq_sum_of_support_subset D (s := F ∪ hfin.toFinset) (by
          intro u hu
          simp only [Finset.coe_union, Set.Finite.coe_toFinset]
          exact Or.inr hu)]
        push_cast
        rfl
    _ ≤ _ := hJ'

end ZeroCount

section Heights
open Complex Filter Set
open scoped Topology

private lemma zeta_order_finite {w : ℂ} (hw : w ≠ 1) : analyticOrderAt riemannZeta w ≠ ⊤ := by
  have hc := isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)
  refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hc.isPreconnected
    (x := 2) (by simp) hw ?_
  rw [analyticOrderAt_eq_zero.mpr
    (Or.inr (riemannZeta_ne_zero_of_one_le_re (s := 2) (by norm_num)))]
  simp

private lemma zeta_mult_pos {w : ℂ} (hw : riemannZeta w = 0) :
    1 ≤ analyticOrderNatAt riemannZeta w := by
  have h1 : w ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hw
  have h := analyticOrderAt_ne_zero.mpr ⟨analyticOn_riemannZeta w h1, hw⟩
  rw [← Nat.cast_analyticOrderNatAt (zeta_order_finite h1)] at h
  exact Nat.one_le_iff_ne_zero.mpr (fun he => h (by simp [he]))

private lemma gap_in_quarter (F : Finset ℂ) (T : ℝ) :
    ∃ t ∈ Icc T (T + 1 / 4), ∀ w ∈ F, 1 / (8 * (F.card + 1 : ℝ)) ≤ |w.im - t| := by
  classical
  let d : ℝ := 1 / (8 * (F.card + 1 : ℝ))
  have hd : 0 < d := by unfold d; positivity
  let t : ℕ → ℝ := fun j => T + 2 * j * d
  have ht (j : ℕ) (hj : j ∈ Finset.range (F.card + 1)) : t j ∈ Icc T (T + 1 / 4) := by
    have hj' : (j : ℝ) ≤ F.card := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ _⟩
    unfold d
    field_simp
    linarith
  by_contra! h
  choose w hw he using fun j hj => h (t j) (ht j hj)
  have hlt (i j : ℕ) (hi : i ∈ Finset.range (F.card + 1))
      (hj : j ∈ Finset.range (F.card + 1)) (hij : i < j) : w i hi ≠ w j hj := by
    intro eq
    have h1 : |(w i hi).im - t i| < d := he i hi
    have h2 : |(w j hj).im - t j| < d := he j hj
    rw [eq] at h1
    have h3 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    unfold t at h1 h2
    nlinarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
  have hcard := Finset.card_le_card_of_injOn (fun j : {j // j ∈ Finset.range (F.card + 1)} =>
    w j j.property) (s := Finset.univ) (t := F) (fun j _ => hw j j.property) (by
      intro i _ j _ hij
      apply Subtype.ext
      exact le_antisymm (le_of_not_gt fun h => hlt _ _ _ _ h hij.symm)
        (le_of_not_gt fun h => hlt _ _ _ _ h hij))
  simp at hcard

private lemma exists_avoiding_height :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ |T| → ∃ t ∈ Icc T (T + 1 / 4),
      ∀ w ∈ nontrivialZeros, 1 / (C * Real.log |T|) ≤ |w.im - t| := by
  classical
  obtain ⟨A, hA⟩ := exists_sum_mult_le_log
  refine ⟨8 * (|A| + 1), by positivity, fun T hT => ?_⟩
  have hl : 1 ≤ Real.log |T| := (Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_d9])
  let S := {w ∈ nontrivialZeros | |w.im - T| ≤ 1 / 2}
  have hfin : S.Finite := by
    refine (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.reProdIm
      (isCompact_Icc (a := T - 1 / 2) (b := T + 1 / 2))).inter_riemannZetaZeros_finite.subset ?_
    rintro w ⟨⟨hz, h0, h1⟩, ht⟩
    rw [abs_le] at ht
    exact ⟨⟨⟨h0.le, h1.le⟩, by constructor <;> linarith⟩, hz⟩
  let F := hfin.toFinset
  have hm : ∀ w, w ∈ F ↔ w ∈ nontrivialZeros ∧ |w.im - T| ≤ 1 / 2 :=
    fun _ => Set.Finite.mem_toFinset _
  have hc : (F.card : ℝ) ≤ |A| * Real.log |T| := by
    calc (F.card : ℝ) = ∑ _w ∈ F, (1 : ℝ) := by simp
      _ ≤ ∑ w ∈ F, (analyticOrderNatAt riemannZeta w : ℝ) := by
        refine Finset.sum_le_sum fun w hw => ?_
        exact_mod_cast zeta_mult_pos (((hm w).mp hw).1.1)
      _ ≤ A * Real.log |T| := hA T hT F fun w hw =>
        ⟨((hm w).mp hw).1.2.1, ((hm w).mp hw).1.2.2, ((hm w).mp hw).2⟩
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  obtain ⟨t, ht, hgap⟩ := gap_in_quarter F T
  refine ⟨t, ht, fun w hw => ?_⟩
  refine le_trans (one_div_le_one_div_of_le (by positivity : 0 < 8 * (F.card + 1 : ℝ))
    (show 8 * (F.card + 1 : ℝ) ≤ 8 * (|A| + 1) * Real.log |T| by nlinarith)) ?_
  by_cases hwf : w ∈ F
  · exact hgap _ hwf
  · have hfar : 1 / 2 < |w.im - T| := lt_of_not_ge (fun h => hwf ((hm w).mpr ⟨hw, h⟩))
    have h8 : 1 / (8 * (F.card + 1 : ℝ)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) F.card])
    rcases lt_abs.mp hfar with h | h
    · linarith [le_abs_self (w.im - t), ht.2]
    · linarith [neg_le_abs (w.im - t), ht.1]

end Heights

section PerronResidues

open Complex RectilinearRectangle Set Filter
open scoped Topology Interval

private lemma zeta_ne_left {s : ℂ} (h0 : -3 / 2 ≤ s.re) (h1 : s.re ≤ 0) :
    riemannZeta s ≠ 0 := by
  by_cases hs : s = 0
  · simp [hs, riemannZeta_zero]
  have hp : 1 ≤ (1 - s).re := by simp; linarith
  have hne : ∀ n : ℕ, 1 - s ≠ -n := by
    intro n h
    rw [h, neg_re, natCast_re] at hp
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hne1 : 1 - s ≠ 1 := by simpa using hs
  have hcos : cos (Real.pi * (1 - s) / 2) ≠ 0 := by
    rw [Complex.cos_ne_zero_iff]
    intro k hk
    have he : 1 - s = 2 * k + 1 := by
      apply mul_left_cancel₀ (show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero)
      linear_combination 2 * hk
    have hr := congrArg Complex.re he
    norm_num at hr
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by linarith)
    have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    have : k = 0 := by omega
    exact hs (by simpa [this] using he)
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hpow : (2 * Real.pi : ℂ) ^ (-(1 - s)) ≠ 0 := by simp [Complex.cpow_def, hπ]
  have h := riemannZeta_one_sub hne hne1
  rw [sub_sub_cancel] at h
  rw [h]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow)
    (Gamma_ne_zero hne)) hcos) (riemannZeta_ne_zero_of_one_le_re hp)

private lemma SimplePart.mul_right {f g : ℂ → ℂ} {w c : ℂ} (hf : SimplePart f w c)
    (hg : AnalyticAt ℂ g w) : SimplePart (fun z => f z * g z) w (c * g w) := by
  obtain ⟨q, hq, he⟩ := hf
  refine ⟨fun z => q z * g z + c * dslope g w z,
    (hq.mul hg).add (analyticAt_const.mul (hg.dslope w)), ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with z hz hzw
  have h := sub_smul_dslope g w z
  rw [smul_eq_mul] at h
  have hn : z - w ≠ 0 := sub_ne_zero.mpr hzw
  rw [hz]
  field_simp
  linear_combination -c * h

private lemma neg_logDeriv_zero_part {w : ℂ} (hw : w ≠ 1) :
    SimplePart (fun z => -logDeriv riemannZeta z) w (-(analyticOrderNatAt riemannZeta w : ℂ)) := by
  obtain ⟨g, hg, hg0, he⟩ :=
    (analyticOn_riemannZeta w hw).analyticOrderAt_ne_top.mp (zeta_order_finite hw)
  refine ⟨fun z => -(deriv g z / g z), (hg.deriv.div hg hg0).neg, ?_⟩
  simp only [smul_eq_mul] at he
  filter_upwards [(logDeriv_congr_nhds he).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z h hz hn hzw
  have hd := (hasDerivAt_id' z).sub_const w
  rw [h, logDeriv_fun_mul (f := fun y => (y - w) ^ analyticOrderNatAt riemannZeta w)
    z (pow_ne_zero _ (sub_ne_zero.mpr hzw)) hn
    (hd.differentiableAt.pow _) hz.differentiableAt, logDeriv_fun_pow hd.differentiableAt]
  simp only [logDeriv_apply, hd.deriv]
  ring

private lemma neg_logDeriv_one_part : SimplePart (fun z => -logDeriv riemannZeta z) 1 1 := by
  have ha := differentiable_riemannZeta₁.analyticAt 1
  refine ⟨fun z => -(deriv riemannZeta₁ z / riemannZeta₁ z),
    (ha.deriv.div ha (by simp [riemannZeta₁_one])).neg, ?_⟩
  filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add] with z hz
  rw [logDeriv_apply, hz]
  ring

private noncomputable def perronFactor (x : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ) ^ (z + 2) / (z * (z + 1) * (z + 2))

private noncomputable def perronIntegrand (x : ℝ) (z : ℂ) : ℂ :=
  -logDeriv riemannZeta z * perronFactor x z

private lemma factor_analytic {x : ℝ} (hx : 0 < x) {z : ℂ} (hr : -1 < z.re) (hz : z ≠ 0) :
    AnalyticAt ℂ (perronFactor x) z := by
  have h1 : z + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have h2 : z + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; norm_num at this; linarith
  exact (analyticAt_const.cpow (analyticAt_id.add analyticAt_const)
        (ofReal_mem_slitPlane.mpr hx)).div
    ((analyticAt_id.mul (analyticAt_id.add analyticAt_const)).mul
      (analyticAt_id.add analyticAt_const))
    (mul_ne_zero (mul_ne_zero hz h1) h2)

private lemma integrand_zero_part {x : ℝ} (hx : 0 < x) :
    SimplePart (perronIntegrand x) 0 (-Real.log (2 * Real.pi) * (x : ℂ) ^ 2 / 2) := by
  let g : ℂ → ℂ := fun z => -logDeriv riemannZeta z *
    ((x : ℂ) ^ (z + 2) / ((z + 1) * (z + 2)))
  have hz := analyticOn_riemannZeta 0 (by simp)
  have hg : AnalyticAt ℂ g 0 := by
    exact (hz.deriv.div hz (by norm_num [riemannZeta_zero])).neg.mul
      ((analyticAt_const.cpow (analyticAt_id.add analyticAt_const)
        (ofReal_mem_slitPlane.mpr hx)).div
        ((analyticAt_id.add analyticAt_const).mul (analyticAt_id.add analyticAt_const))
        (by norm_num))
  have hg0 : g 0 = -Real.log (2 * Real.pi) * (x : ℂ) ^ 2 / 2 := by
    simp only [g, logDeriv_apply, deriv_riemannZeta_zero, riemannZeta_zero, zero_add,
      Complex.cpow_ofNat, Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi)]
    push_cast
    ring
  have hi : SimplePart (fun z => z⁻¹) 0 1 := ⟨fun _ => 0, analyticAt_const, by simp⟩
  obtain ⟨q, hq, he⟩ := hi.mul_right hg
  refine ⟨q, hq, ?_⟩
  filter_upwards [he] with z hz'
  rw [one_mul, hg0] at hz'
  rw [← hz']
  unfold perronIntegrand perronFactor g
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma integrand_one_part {x : ℝ} (hx : 0 < x) :
    SimplePart (perronIntegrand x) 1 ((x : ℂ) ^ 3 / 6) := by
  have h := neg_logDeriv_one_part.mul_right (factor_analytic hx (z := 1) (by norm_num) one_ne_zero)
  have he : perronFactor x 1 = (x : ℂ) ^ 3 / 6 := by
    unfold perronFactor
    norm_num [show (1 : ℂ) + 2 = 3 by norm_num, Complex.cpow_ofNat]
  rwa [one_mul, he] at h

end PerronResidues

section ShiftRectangle

open Complex RectilinearRectangle Filter Set

private lemma finite_window (u v : ℝ) :
    {w : nontrivialZeros | u < (w : ℂ).im ∧ (w : ℂ).im < v}.Finite := by
  have hfin := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm
    (isCompact_Icc (a := u) (b := v))).inter_riemannZetaZeros_finite
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨w, hz, h0, h1⟩ ⟨hwu, hwv⟩
  exact ⟨⟨⟨h0.le, h1.le⟩, hwu.le, hwv.le⟩, hz⟩

private noncomputable def window (u v : ℝ) : Finset nontrivialZeros :=
  (finite_window u v).toFinset

private lemma shift_rectangle {x u v : ℝ} (hx : 0 < x) (hu : u < 0) (hv : 0 < v)
    (hu' : ∀ w ∈ nontrivialZeros, w.im ≠ u) (hv' : ∀ w ∈ nontrivialZeros, w.im ≠ v) :
    (ofBounds (-1/2) 2 u v).boundaryIntegral (perronIntegrand x) =
      2 * Real.pi * I * (((x ^ 3 / 6 - Real.log (2 * Real.pi) * x ^ 2 / 2 : ℝ) : ℂ) -
        ∑ w ∈ window u v, (analyticOrderNatAt riemannZeta (w : ℂ) : ℂ) *
          (x : ℂ) ^ ((w : ℂ) + 2) / ((w : ℂ) * ((w : ℂ) + 1) * ((w : ℂ) + 2))) := by
  classical
  let S := (window u v).map (Function.Embedding.subtype _)
  have hmem : ∀ w, w ∈ S ↔ w ∈ nontrivialZeros ∧ u < w.im ∧ w.im < v := by
    intro w
    simp only [S, Finset.mem_map, window, Finite.mem_toFinset, mem_ofPred_eq,
      Function.Embedding.coe_subtype]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩, fun h => ⟨⟨w, h.1⟩, h.2, rfl⟩⟩
  let c : ℂ → ℂ := fun w => if w = 0 then -Real.log (2 * Real.pi) * (x : ℂ) ^ 2 / 2
      else if w = 1 then (x : ℂ) ^ 3 / 6
      else -(analyticOrderNatAt riemannZeta w : ℂ) * perronFactor x w
  have h0 : 0 ∉ S := fun h => (lt_irrefl 0) ((hmem _).mp h).1.2.1
  have h1 : 1 ∉ S := fun h => (lt_irrefl 1) ((hmem _).mp h).1.2.2
  let P := insert (0 : ℂ) (insert (1 : ℂ) S)
  have hi : ∀ w ∈ P, Inside (ofBounds (-1/2) 2 u v) w := by
    intro w hw
    simp only [P, Finset.mem_insert, hmem] at hw
    rcases hw with rfl | rfl | ⟨⟨_, h, h'⟩, hu, hv⟩ <;>
      norm_num [Inside] <;> constructor <;>
        first | linarith | exact ⟨by linarith, by linarith, by linarith⟩
  have hd : ∀ z ∈ (ofBounds (-1/2) 2 u v).carrier, z ∉ P → AnalyticAt ℂ (perronIntegrand x) z := by
    intro z hz hp
    simp only [carrier, Rectangle, mem_reProdIm, ofBounds_first_re, ofBounds_second_re,
      ofBounds_first_im, ofBounds_second_im, uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 2),
      uIcc_of_le (hu.trans hv).le, mem_Icc] at hz
    simp only [P, Finset.mem_insert, not_or] at hp
    have ha := analyticOn_riemannZeta z hp.2.1
    have hne : riemannZeta z ≠ 0 := by
      intro he
      have hnt : z ∈ nontrivialZeros :=
        ⟨he, lt_of_not_ge fun h => zeta_ne_left (by linarith [hz.1.1]) h he,
          lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h he⟩
      exact hp.2.2 ((hmem z).mpr ⟨hnt, lt_of_le_of_ne hz.2.1 (hu' z hnt).symm,
        lt_of_le_of_ne hz.2.2 (hv' z hnt)⟩)
    exact (ha.deriv.div ha hne).neg.mul (factor_analytic hx (by linarith [hz.1.1]) hp.1)
  have hp : ∀ w ∈ P, SimplePart (perronIntegrand x) w (c w) := by
    intro w hw
    simp only [P, Finset.mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · simpa only [c, ite_true] using integrand_zero_part hx
    · simpa only [c, one_ne_zero, ite_false, ite_true] using integrand_one_part hx
    have hw0 : w ≠ 0 := ne_of_mem_of_not_mem hw h0
    have hw1 : w ≠ 1 := ne_of_mem_of_not_mem hw h1
    simp only [c, ite_eq_right hw0, ite_eq_right hw1]
    exact (neg_logDeriv_zero_part hw1).mul_right
      (factor_analytic hx (by linarith [((hmem w).mp hw).1.2.1]) hw0)
  rw [boundary_residues P c _ hi hd hp, Finset.sum_insert (by simp [h0]), Finset.sum_insert h1]
  have hsum : ∑ w ∈ S, c w = -(∑ w ∈ window u v, (analyticOrderNatAt riemannZeta (w : ℂ) : ℂ) *
      (x : ℂ) ^ ((w : ℂ) + 2) / ((w : ℂ) * ((w : ℂ) + 1) * ((w : ℂ) + 2))) := by
    unfold S
    rw [Finset.sum_map, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hm : (w : ℂ) ∈ S := Finset.mem_map.mpr ⟨w, hw, rfl⟩
    simp only [Function.Embedding.coe_subtype, c, ite_eq_right (ne_of_mem_of_not_mem hm h0),
      ite_eq_right (ne_of_mem_of_not_mem hm h1), perronFactor]
    ring
  rw [hsum]
  simp only [c, ite_true, one_ne_zero, ite_false]
  push_cast
  ring

end ShiftRectangle

section LeftLine

open Complex Filter MeasureTheory Set ArithmeticFunction

private lemma digamma_linear {s : ℂ} (hs : 1 < s.re) :
    ‖digamma s‖ ≤ 2 * ‖s - 1‖ + 1 := by
  have h := Complex.hasSum_digamma_series s hs
  have hm := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  norm_num [Finset.sum_range_one] at hm
  have hb (j : ℕ) : ‖digammaSeriesTerm j s‖ ≤ ‖s - 1‖ * (((j : ℝ) + 1) ^ 2)⁻¹ := by
    have hj := Nat.cast_nonneg (α := ℝ) j
    have ha : (j : ℝ) + 1 ≤ ‖(j : ℂ) + s‖ := by
      refine le_trans ?_ (re_le_norm _)
      simp; linarith
    have hc : (j : ℂ) + s ≠ 0 := norm_pos_iff.mp (by linarith)
    have he : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hnorm : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
      simpa using Complex.norm_of_nonneg (show (0 : ℝ) ≤ j + 1 by positivity)
    rw [digammaSeriesTerm, div_sub_div _ _ he hc, one_mul, mul_one,
      show (j : ℂ) + s - (j + 1) = s - 1 by ring, norm_div, norm_mul, hnorm,
      ← div_eq_mul_inv, sq]
    gcongr
  have hs' := h.summable.norm.tsum_le_tsum hb (hm.summable.mul_left ‖s - 1‖)
  rw [tsum_mul_left, hm.tsum_eq] at hs'
  have he : ‖(Real.eulerMascheroniConstant : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (show 0 ≤ Real.eulerMascheroniConstant by
      linarith [Real.one_half_lt_eulerMascheroniConstant])]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hn := norm_tsum_le_tsum_norm h.summable.norm
  rw [h.tsum_eq] at hn
  have hp : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have ht := norm_sub_le (digamma s + (Real.eulerMascheroniConstant : ℂ))
    (Real.eulerMascheroniConstant : ℂ)
  rw [add_sub_cancel_right] at ht
  nlinarith [norm_nonneg (s - 1)]

private lemma norm_tan_line {s : ℂ} (hs : s.re = 3 / 2) :
    ‖Complex.tan (Real.pi * s / 2)‖ ≤ 1 := by
  let z : ℂ := Real.pi * s / 2
  have h : (Real.pi : ℂ) / 2 - z = starRingEnd ℂ z - Real.pi := by
    apply Complex.ext <;> simp only [sub_re, sub_im, conj_re, conj_im, ofReal_re, ofReal_im,
      z, hs, mul_re, mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring
  have he : ‖Complex.cos z‖ = ‖Complex.sin z‖ := by
    rw [← Complex.sin_pi_div_two_sub, h, Complex.sin_sub_pi, norm_neg, Complex.sin_conj,
      RCLike.norm_conj]
  change ‖Complex.tan z‖ ≤ _
  rw [Complex.tan_eq_sin_div_cos, norm_div, he]
  exact div_self_le_one _

private lemma tsum_rpow_bound : (∑' n : ℕ, (n : ℝ) ^ (-(5 / 4 : ℝ))) ≤ 5 := by
  have hA : AntitoneOn (fun x : ℝ => x ^ (-(5 / 4 : ℝ))) (Ici (↑(1 : ℕ) : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (by norm_num at ha; linarith) hab (by norm_num)
  have ht := hA.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
    (fun t ht => Real.rpow_nonneg (by norm_num at ht; linarith) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at ht
  have hm := Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)
  rw [← hm.sum_add_tsum_nat_add 2]
  norm_num [Finset.sum_range_succ, show ∀ n : ℕ, n + 1 + 1 = n + 2 from fun _ => rfl] at ht ⊢
  linarith

private lemma norm_logDeriv_right {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖logDeriv riemannZeta s‖ ≤ 20 := by
  have hs1 : 1 < s.re := by linarith
  have hL := LSeriesSummable_vonMangoldt hs1
  rw [← norm_neg, logDeriv_apply, ← neg_div, ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1,
    LSeries]
  refine (norm_tsum_le_tsum_norm hL.norm).trans ?_
  have hm := Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)
  refine le_trans (hL.norm.tsum_le_tsum (fun n => ?_) (hm.mul_left 4)) ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hnp : (0 : ℝ) < n := by linarith
    rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg]
    have hl : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnp (1 / 4 : ℝ))
      rw [Real.log_rpow hnp] at h
      linarith
    calc ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re
        ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (3 / 2 : ℝ) := by
          exact (div_le_div_of_nonneg_right (vonMangoldt_le_log.trans hl)
            (by positivity)).trans (div_le_div_of_nonneg_left (by positivity)
              (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 hs))
      _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hnp]; norm_num
  · rw [tsum_mul_left]
    linarith [tsum_rpow_bound]

private lemma norm_logDeriv_left {z : ℂ} (hz : z.re = -1 / 2) :
    ‖logDeriv riemannZeta z‖ ≤ 30 * ‖z + 2‖ := by
  let s := 1 - z
  have hs : s.re = 3 / 2 := by simp [s, hz]; norm_num
  have hsn : ∀ n : ℤ, s ≠ n := by
    intro n hn
    rw [hn, intCast_re] at hs
    have h1 : 1 < n := by exact_mod_cast (show (1 : ℝ) < n by linarith)
    have h2 : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
    omega
  have hf := logDeriv_riemannZeta_one_sub hsn (riemannZeta_ne_zero_of_one_le_re (by linarith))
  rw [show 1 - s = z by unfold s; ring] at hf
  have hlog : ‖Complex.log (2 * Real.pi)‖ ≤ 6 := by
    rw [← Complex.ofReal_ofNat 2, ← ofReal_mul, ← ofReal_log (by positivity),
      Complex.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi), Real.pi_lt_d2]
  have htan : ‖Real.pi / 2 * Complex.tan (Real.pi * s / 2)‖ ≤ 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_ofNat]
    nlinarith [Real.pi_pos, Real.pi_lt_d2, norm_tan_line hs]
  have hlow : 3 / 2 ≤ ‖z + 2‖ := by
    have h := re_le_norm (z + 2)
    norm_num [hz] at h
    linarith
  have hle : ‖s - 1‖ ≤ ‖z + 2‖ := by
    rw [show s - 1 = -z by unfold s; ring, norm_neg, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    norm_num [hz]
  rw [show logDeriv riemannZeta z = Complex.log (2 * Real.pi) - digamma s +
      Real.pi / 2 * Complex.tan (Real.pi * s / 2) - logDeriv riemannZeta s by linear_combination hf]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (norm_logDeriv_right hs.ge)).trans ?_
  refine (add_le_add (add_le_add (norm_sub_le _ _) htan) le_rfl).trans ?_
  linarith [digamma_linear (s := s) (by linarith)]

end LeftLine

section VerticalIntegrals

open Complex Filter MeasureTheory Set ArithmeticFunction
open scoped Topology

private lemma integrand_continuous {x σ : ℝ} (hx : 0 < x) (hσ : σ = -1 / 2 ∨ σ = 2) :
    Continuous (fun t : ℝ => perronIntegrand x (σ + t * I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let z : ℂ := σ + t * I
  have hz : z.re = σ := by simp [z]
  have h1 : z ≠ 1 := fun h => by rw [h, one_re] at hz; rcases hσ with h | h <;> linarith
  have h0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; rcases hσ with h | h <;> linarith
  have ha := analyticOn_riemannZeta z h1
  have hne : riemannZeta z ≠ 0 := by
    rcases hσ with h | h
    · exact zeta_ne_left (by linarith) (by linarith)
    · exact riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hr : -1 < z.re := by rcases hσ with h | h <;> linarith
  have hd : AnalyticAt ℂ (perronIntegrand x) z :=
    (ha.deriv.div ha hne).neg.mul (factor_analytic hx hr h0)
  exact hd.continuousAt.comp (f := fun t : ℝ => (σ : ℂ) + t * I) (by fun_prop)

private lemma norm_integrand_left {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖perronIntegrand x (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
      120 * x ^ (3 / 2 : ℝ) * (1 + t ^ 2)⁻¹ := by
  let z := (((-1 / 2 : ℝ) : ℂ) + t * I)
  have hz : z.re = -1 / 2 := by simp [z]
  have hi : z.im = t := by simp [z]
  have he : ‖z + 1‖ = ‖z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp [hz]; ring
  have hs : ‖z‖ ^ 2 = 1 / 4 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hz, hi]; ring
  have h2 : 0 < ‖z + 2‖ := by
    have := re_le_norm (z + 2)
    norm_num [hz] at this
    linarith
  change ‖perronIntegrand x z‖ ≤ _
  rw [perronIntegrand, perronFactor, norm_mul, norm_neg, norm_div, norm_mul, norm_mul,
    he, ← sq, hs, norm_cpow_eq_rpow_re_of_pos hx, show (z + 2).re = 3 / 2 by simp [hz]; norm_num]
  refine (mul_le_mul_of_nonneg_right (norm_logDeriv_left hz) (by positivity)).trans ?_
  field_simp
  nlinarith [sq_nonneg t]

private lemma left_integral_bound {x u v : ℝ} (hx : 0 < x) (huv : u ≤ v) :
    ‖∫ t : ℝ in u..v, perronIntegrand x (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
      2 * Real.pi * (100 * x ^ (3 / 2 : ℝ)) := by
  rw [intervalIntegral.integral_of_le huv]
  have hmaj := integrable_inv_one_add_sq.const_mul (120 * x ^ (3 / 2 : ℝ))
  refine (norm_integral_le_of_norm_le hmaj.integrableOn
    (ae_of_all _ (norm_integrand_left hx))).trans ?_
  refine (setIntegral_le_integral hmaj (ae_of_all _ fun t => by positivity)).trans ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  nlinarith [show 0 ≤ Real.pi * x ^ (3 / 2 : ℝ) by positivity]

private lemma right_integrable {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => perronIntegrand x (2 + t * I)) := by
  have h := (verticalIntegrable_one_div_mul_mul (σ := 2) (by norm_num)).norm
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  refine (h.const_mul (20 * x ^ (4 : ℝ))).mono'
    (integrand_continuous hx (.inr rfl)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  let z := ((2 : ℝ) : ℂ) + t * I
  have hz : z.re = 2 := by simp [z]
  change ‖perronIntegrand x z‖ ≤ 20 * x ^ (4 : ℝ) * ‖1 / (z * (z + 1) * (z + 2))‖
  rw [perronIntegrand, perronFactor, norm_mul, norm_neg, norm_div, norm_div, norm_one,
    norm_cpow_eq_rpow_re_of_pos hx, show (z + 2).re = 4 by norm_num [hz] ]
  refine (mul_le_mul_of_nonneg_right (norm_logDeriv_right (by linarith : 3 / 2 ≤ z.re))
    (by positivity)).trans ?_
  exact le_of_eq (by ring)

private lemma right_integral {x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ, perronIntegrand x (2 + t * I)) =
      (2 * Real.pi : ℂ) * ((x : ℂ) ^ 2 * mellinInv 2
        (fun s => LSeries (fun n => (Λ n : ℂ)) s * (1 / (s * (s + 1) * (s + 2)))) x⁻¹) := by
  rw [mellinInv, Complex.real_smul, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  set z := ((2 : ℝ) : ℂ) + t * I
  have hz : z.re = 2 := by simp [z]
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hpow : ((x⁻¹ : ℝ) : ℂ) ^ (-z) = (x : ℂ) ^ z := by
    rw [ofReal_inv, Complex.inv_cpow_ofReal_nonneg hx.le, cpow_neg, inv_inv]
  rw [show (2 : ℂ) + t * I = z by simp [z], perronIntegrand, perronFactor, logDeriv_apply,
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by linarith : 1 < z.re), smul_eq_mul, hpow,
    cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_ofNat, ofReal_div, ofReal_mul,
    ofReal_ofNat, ofReal_one]
  field_simp

end VerticalIntegrals

section DiscEstimate

open Complex Metric Set Filter
open scoped Topology

private lemma ball_logDeriv_bound {g : ℂ → ℂ} {c s : ℂ} {M : ℝ} (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball c 3)) (hn : ∀ z ∈ ball c 3, g z ≠ 0)
    (hb : ∀ z ∈ ball c 3, ‖g z‖ ≤ Real.exp M * ‖g c‖) (hs : ‖s - c‖ ≤ 5 / 2) :
    ‖logDeriv g s‖ ≤ 88 * M := by
  have hc : c ∈ ball c 3 := mem_ball_self (by norm_num)
  have hq : DifferentiableOn ℂ (logDeriv g) (ball c 3) := (hg.deriv isOpen_ball).div hg hn
  obtain ⟨L, hL⟩ := hq.isExactOn_ball
  let f := fun w : ℂ => L (c + w) - L c
  have hcw : ∀ w ∈ ball (0 : ℂ) 3, c + w ∈ ball c 3 := fun w hw => by
    simpa [mem_ball, dist_eq_norm] using hw
  have hf : ∀ w ∈ ball (0 : ℂ) 3, HasDerivAt f (logDeriv g (c + w)) w := by
    intro w hw
    simpa [Function.comp_def, f] using ((hL _ (hcw w hw)).comp w
      ((hasDerivAt_id' w).const_add c)).sub_const (L c)
  have hfr : MapsTo f (ball 0 3) {z | z.re ≤ M} := by
    have hz (z : ℂ) (h : z ∈ ball c 3) : HasDerivAt (fun z => g z * Complex.exp (-L z)) 0 z := by
      convert (hg.differentiableAt (isOpen_ball.mem_nhds h)).hasDerivAt.mul
        (hL z h).neg.cexp using 1
      have := hn z h
      rw [logDeriv_apply]
      field_simp
      ring
    intro w hw
    have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c 3).isPreconnected
      (fun z hz' => (hz z hz').differentiableAt.differentiableWithinAt)
      (fun z hz' => (hz z hz').deriv) (hcw w hw) hc
    have h : g (c + w) = Complex.exp (f w) * g c := by
      have h := eq
      rw [Complex.exp_neg, Complex.exp_neg] at h
      rw [show f w = L (c + w) - L c from rfl, Complex.exp_sub]
      field_simp at h ⊢
      linear_combination h
    have h' := hb _ (hcw w hw)
    rw [h, norm_mul, Complex.norm_exp] at h'
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right h' (norm_pos_iff.mpr (hn c hc)))
  have hdf : DifferentiableOn ℂ f (ball 0 3) :=
    fun w hw => (hf w hw).differentiableAt.differentiableWithinAt
  have hrad (w : ℂ) (hw : w ∈ closedBall (s - c) (1 / 4)) : ‖w‖ ≤ 11 / 4 := by
    rw [mem_closedBall, dist_eq_norm] at hw
    linarith [norm_le_norm_sub_add w (s - c)]
  have hsub : closedBall (s - c) (1 / 4) ⊆ ball (0 : ℂ) 3 := fun w hw => by
    rw [mem_ball, dist_zero_right]; linarith [hrad w hw]
  have hcauchy : ‖deriv f (s - c)‖ ≤ 22 * M / (1 / 4) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num : (1 / 4 : ℝ) ≠ 0)]
      exact hdf.mono hsub
    · intro w hw
      have hw' := sphere_subset_closedBall hw
      refine (Complex.borelCaratheodory_zero hM hdf hfr (by norm_num) (hsub hw')
        (by simp [f])).trans ?_
      rw [div_le_iff₀ (by linarith [hrad w hw'])]
      nlinarith [hrad w hw']
  have h := (hf (s - c) (hsub (mem_closedBall_self (by norm_num)))).deriv
  rw [h, add_sub_cancel] at hcauchy
  linarith

private noncomputable def reflectFactor (c w z : ℂ) : ℂ :=
  (7 / 2 : ℂ) ^ 2 - starRingEnd ℂ (w - c) * (z - c)

private lemma norm_reflectFactor_sphere {c w z : ℂ} (hz : ‖z - c‖ = 7 / 2) :
    ‖reflectFactor c w z‖ = ‖z - w‖ * (7 / 2) := by
  have h : starRingEnd ℂ (z - c) * (z - c) = (7 / 2 : ℂ) ^ 2 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hz]
    push_cast; rfl
  rw [reflectFactor, ← h, ← sub_mul, ← map_sub, sub_sub_sub_cancel_right, norm_mul,
    RCLike.norm_conj, hz]

private lemma norm_reflectFactor_lower {c w z : ℂ} (hw : ‖w - c‖ ≤ 3) (hz : ‖z - c‖ ≤ 3) :
    3 ≤ ‖reflectFactor c w z‖ := by
  unfold reflectFactor
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_pow, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, norm_mul, RCLike.norm_conj]
  nlinarith [norm_nonneg (z - c), norm_nonneg (w - c)]

private lemma deriv_reflectFactor (c w s : ℂ) :
    HasDerivAt (reflectFactor c w) (-(starRingEnd ℂ (w - c))) s := by
  unfold reflectFactor
  simpa only [mul_one] using ((((hasDerivAt_id' s).sub_const c).const_mul
    (starRingEnd ℂ (w - c))).const_sub ((7 / 2 : ℂ) ^ 2))

end DiscEstimate

section Removal

open Complex Metric Set Filter
open scoped Topology

private lemma disc_max {g : ℂ → ℂ} {c : ℂ} {A : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall c (7 / 2)))
    (hb : ∀ z ∈ sphere c (7 / 2), ‖g z‖ ≤ A) : ∀ z ∈ closedBall c (7 / 2), ‖g z‖ ≤ A := by
  have hd : DiffContOnCl ℂ g (ball c (7 / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (7 / 2 : ℝ) ≠ 0)]
    exact hg.differentiableOn
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
  · rwa [frontier_ball c (by norm_num : (7 / 2 : ℝ) ≠ 0)]
  · rwa [closure_ball c (by norm_num : (7 / 2 : ℝ) ≠ 0)]

private lemma remove_zero_disc {g : ℂ → ℂ} {s c w : ℂ} {A L : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall c (7 / 2))) (hc : g c ≠ 0)
    (hb : ∀ z ∈ sphere c (7 / 2), ‖g z‖ ≤ A * ‖g c‖) (hA : 0 ≤ A)
    (hs : ‖s - c‖ ≤ 5 / 2)
    (hgap : ∀ z, ‖z - c‖ ≤ 3 → g z = 0 → 1 ≤ ‖s - z‖ * L)
    (hw : ‖w - c‖ ≤ 3) (hw0 : g w = 0) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall c (7 / 2)) ∧ f c ≠ 0 ∧
      (∀ z ∈ sphere c (7 / 2), ‖f z‖ ≤ (A * (6 / 7)) * ‖f c‖) ∧
      (∀ z, ‖z - c‖ ≤ 3 → f z = 0 → 1 ≤ ‖s - z‖ * L) ∧
      ‖logDeriv g s‖ ≤ L + ‖logDeriv f s‖ + 1 := by
  let h := dslope g w
  let q := reflectFactor c w
  let f := fun z => h z * q z
  have he (z : ℂ) : g z = (z - w) * h z := by
    simpa [hw0, smul_eq_mul, h] using (sub_smul_dslope g w z).symm
  have hq (z : ℂ) (hz : ‖z - c‖ ≤ 3) : q z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (norm_reflectFactor_lower hw hz))
  refine ⟨f, fun z hz => ((hg _ hz).dslope w).mul ?_, ?_, ?_, ?_, ?_⟩
  · exact analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  · refine mul_ne_zero (fun h0 => hc ?_) (hq _ (by simp))
    rw [he c, h0, mul_zero]
  · intro z hz
    have hz' : ‖z - c‖ = 7 / 2 := by simpa [mem_sphere, dist_eq_norm] using hz
    have hc' : ‖g c‖ ≤ 3 * ‖h c‖ := by
      rw [he c, norm_mul, norm_sub_rev]
      gcongr
    have hfc : ‖f c‖ = ‖h c‖ * (7 / 2) ^ 2 := by
      simp [f, q, reflectFactor, norm_pow]
    calc ‖f z‖ = (7 / 2) * ‖g z‖ := by
          rw [he z, show f z = h z * reflectFactor c w z from rfl, norm_mul, norm_mul,
            norm_reflectFactor_sphere hz']
          ring
      _ ≤ (7 / 2) * (A * (3 * ‖h c‖)) := by
          exact mul_le_mul_of_nonneg_left ((hb z hz).trans
            (mul_le_mul_of_nonneg_left hc' hA)) (by norm_num)
      _ = _ := by rw [hfc]; ring
  · intro z hz h0
    have hh0 := (mul_eq_zero.mp h0).resolve_right (hq z hz)
    exact hgap z hz (by rw [he z, hh0, mul_zero])
  have hsz : ‖s - c‖ ≤ 3 := by linarith
  have hn : g s ≠ 0 := fun h0 => by have := hgap s hsz h0; norm_num at this
  have hn' : (s - w) * h s ≠ 0 := (he s) ▸ hn
  have hsw : s - w ≠ 0 := left_ne_zero_of_mul hn'
  have hhs : h s ≠ 0 := right_ne_zero_of_mul hn'
  have dh : DifferentiableAt ℂ h s :=
    ((hg s (by rw [mem_closedBall, dist_eq_norm]; linarith)).dslope w).differentiableAt
  have dq := deriv_reflectFactor c w s
  have hgf : logDeriv g s = (s - w)⁻¹ + logDeriv f s - logDeriv q s := by
    have hl := (hasDerivAt_id' s).sub_const w
    have ht := logDeriv_fun_mul (f := fun z => z - w) (g := h) s hsw hhs hl.differentiableAt dh
    rw [← show g = fun z => (z - w) * h z from funext he] at ht
    rw [ht, show logDeriv f s = logDeriv h s + logDeriv q s from
      logDeriv_fun_mul s hhs (hq s hsz) dh dq.differentiableAt, logDeriv_apply, hl.deriv]
    ring
  have hq1 : ‖logDeriv q s‖ ≤ 1 := by
    rw [logDeriv_apply, norm_div, div_le_one (norm_pos_iff.mpr (hq s hsz)),
      (show deriv q s = _ from dq.deriv), norm_neg, RCLike.norm_conj]
    exact hw.trans (norm_reflectFactor_lower hw hsz)
  have hsw' : ‖(s - w)⁻¹‖ ≤ L := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hsw)]
    simpa only [mul_comm L] using hgap _ hw hw0
  rw [hgf]
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hsw' le_rfl)) hq1)

end Removal

section Landau

open Complex Metric Set Filter
open scoped Topology

private lemma logDeriv_disc {g : ℂ → ℂ} {s c : ℂ} {L : ℝ} (n : ℕ)
    (hg : AnalyticOnNhd ℂ g (closedBall c (7 / 2))) (hc : g c ≠ 0)
    (hb : ∀ z ∈ sphere c (7 / 2), ‖g z‖ ≤ (7 / 6 : ℝ) ^ n * ‖g c‖)
    (hs : ‖s - c‖ ≤ 5 / 2) (hL : 0 < L)
    (hgap : ∀ z, ‖z - c‖ ≤ 3 → g z = 0 → 1 ≤ ‖s - z‖ * L) :
    ‖logDeriv g s‖ ≤ (n + 1 : ℝ) * (89 + L) := by
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases hzero : ∃ w, ‖w - c‖ ≤ 3 ∧ g w = 0
    · obtain ⟨w, hw, hw0⟩ := hzero
      obtain ⟨f, hf, hfc, hfb, hfg, hnorm⟩ :=
        remove_zero_disc hg hc hb (by positivity) hs hgap hw hw0
      cases n with
      | zero =>
        have h := disc_max hf hfb c (mem_closedBall_self (by norm_num))
        rw [pow_zero] at h
        linarith [norm_pos_iff.mpr hfc]
      | succ n =>
        simp only [pow_succ, mul_assoc ((7 / 6 : ℝ) ^ n) (7 / 6 : ℝ) (6 / 7 : ℝ),
          show (7 / 6 : ℝ) * (6 / 7) = 1 by norm_num, mul_one] at hfb
        have h := ih n (Nat.lt_succ_self n) hf hfc hfb hfg
        push_cast
        linarith
    · have hn (z : ℂ) (hz : z ∈ ball c 3) : g z ≠ 0 := fun h =>
        hzero ⟨z, by rw [mem_ball, dist_eq_norm] at hz; exact hz.le, h⟩
      have hsub : ball c 3 ⊆ closedBall c (7 / 2) := ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))
      have hB : ∀ z ∈ ball c 3, ‖g z‖ ≤ Real.exp (n + 1 : ℝ) * ‖g c‖ := by
        intro z hz
        refine (disc_max hg hb z (hsub hz)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have h : (7 / 6 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        refine (pow_le_pow_left₀ (by norm_num) h n).trans ?_
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        linarith
      refine (ball_logDeriv_bound (by positivity) (hg.differentiableOn.mono hsub) hn hB hs).trans ?_
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end Landau

section HorizontalEstimate

open Complex Metric Set Filter
open scoped Topology

private lemma ball_growth_exponent {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ Real.log t → 0 < t →
      ∃ n : ℕ, (n + 1 : ℝ) ≤ B * Real.log t ∧ 3 * (A * (3 * t) ^ 3) ≤ (7 / 6 : ℝ) ^ n := by
  let D := |Real.log (81 * A)| + 3
  have hD : 0 < D := by unfold D; positivity
  have hq : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  refine ⟨D / Real.log (7 / 6) + 2, by positivity, fun t hlt ht => ?_⟩
  let y := D * Real.log t / Real.log (7 / 6)
  have hy : 0 ≤ y := div_nonneg (mul_nonneg hD.le (by linarith)) hq.le
  refine ⟨⌈y⌉₊, ?_, ?_⟩
  · have h := Nat.ceil_lt_add_one hy
    rw [add_mul, div_mul_eq_mul_div]
    unfold y at h
    linarith
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
      show 3 * (A * (3 * t) ^ 3) = 81 * A * t ^ 3 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h := (div_le_iff₀ hq).mp (Nat.le_ceil y)
    unfold D at h
    push_cast
    nlinarith [le_abs_self (Real.log (81 * A)), abs_nonneg (Real.log (81 * A))]

private lemma zeta_ball_bounds {A T t : ℝ} (hA : 0 < A)
    (hg : ∀ z : ℂ, -3 / 2 ≤ z.re → 1 ≤ |z.im| → ‖riemannZeta z‖ ≤ A * (‖z‖ + 2) ^ 3)
    (hT : 6 ≤ |T|) (ht : t ∈ Icc T (T + 1 / 4)) :
    AnalyticOnNhd ℂ riemannZeta (closedBall (2 + t * I) (7 / 2)) ∧
    ∀ z ∈ sphere (2 + t * I) (7 / 2), ‖riemannZeta z‖ ≤ A * (3 * |T|) ^ 3 := by
  let c := (2 : ℂ) + t * I
  have hd : |t - T| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 := abs_sub_abs_le_abs_sub T t
  rw [abs_sub_comm] at h1
  have h2 := abs_sub_abs_le_abs_sub t T
  have him (z : ℂ) (hz : z ∈ closedBall c (7 / 2)) : 1 ≤ |z.im| := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have h := Complex.abs_im_le_norm (z - c)
    have hc : c.im = t := by simp [c]
    rw [sub_im, hc] at h
    have h' := abs_sub_abs_le_abs_sub t z.im
    rw [abs_sub_comm] at h'
    linarith
  refine ⟨analyticOn_riemannZeta.mono ?_, fun z hz => ?_⟩
  · intro z hz h
    have h' := him z hz
    rw [Set.mem_singleton_iff] at h
    norm_num [h] at h'
  have hi := him _ (sphere_subset_closedBall hz)
  have hzc : ‖z - c‖ = 7 / 2 := by simpa [mem_sphere, dist_eq_norm] using hz
  have hr := Complex.abs_re_le_norm (z - c)
  rw [sub_re, show c.re = 2 by simp [c] ] at hr
  have hc : ‖c‖ ≤ 2 + |t| := (norm_add_le _ _).trans (by simp)
  refine (hg z (by linarith [neg_le_abs (z.re - 2)]) hi).trans ?_
  gcongr
  linarith [norm_le_norm_sub_add z c]

private lemma exists_logDeriv_height :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 6 ≤ |T| → ∃ t ∈ Icc T (T + 1 / 4),
      (∀ w ∈ nontrivialZeros, w.im ≠ t) ∧
      ∀ σ ∈ Icc (-1 / 2 : ℝ) 2, ‖logDeriv riemannZeta (σ + t * I)‖ ≤ D * (Real.log |T|) ^ 2 := by
  obtain ⟨C, hC, he⟩ := exists_avoiding_height
  obtain ⟨A, hA, hg⟩ :=
    MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted.norm_riemannZeta_le
  obtain ⟨B, hB, hN⟩ := ball_growth_exponent hA
  refine ⟨B * (89 + C), by positivity, fun T hT => ?_⟩
  have hlt : 1 ≤ Real.log |T| := (Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hl : 0 < Real.log |T| := by linarith
  have hL : 0 < C * Real.log |T| := by positivity
  obtain ⟨n, hn, hn'⟩ := hN |T| hlt (by linarith)
  obtain ⟨t, ht, hgap⟩ := he T (by linarith)
  obtain ⟨ha, hb⟩ := zeta_ball_bounds hA hg hT ht
  refine ⟨t, ht, ?_, fun σ hσ => ?_⟩
  · intro w hw h
    have h' := hgap w hw
    rw [h, sub_self, abs_zero] at h'
    exact (one_div_pos.mpr hL).not_ge h'
  let c := (2 : ℂ) + t * I
  let s := (σ : ℂ) + t * I
  have hc : c.re = 2 := by simp [c]
  have hc' := one_third_le_norm_riemannZeta (s := c) hc.ge
  have hs : ‖s - c‖ ≤ 5 / 2 := by
    rw [show s - c = ((σ - 2 : ℝ) : ℂ) by simp [s, c], norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  refine le_trans (logDeriv_disc (s := s) n ha
    (riemannZeta_ne_zero_of_one_le_re (by simp)) ?_ hs hL ?_) ?_
  · intro z hz
    refine (hb _ hz).trans ?_
    change A * (3 * |T|) ^ 3 ≤ (7 / 6 : ℝ) ^ n * ‖riemannZeta c‖
    nlinarith [show 0 ≤ (7 / 6 : ℝ) ^ n by positivity]
  · intro w hw h0
    have hr := Complex.abs_re_le_norm (w - c)
    rw [sub_re, hc] at hr
    have hw0 : 0 < w.re := lt_of_not_ge fun h =>
      zeta_ne_left (by linarith [neg_le_abs (w.re - 2)]) h h0
    have hw1 : w.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h h0
    have h := Complex.abs_im_le_norm (s - w)
    rw [sub_im, show s.im = t by simp [s], abs_sub_comm] at h
    exact (div_le_iff₀ hL).mp ((hgap w ⟨h0, hw0, hw1⟩).trans h)
  · calc ((n : ℝ) + 1) * (89 + C * Real.log |T|)
        ≤ (B * Real.log |T|) * ((89 + C) * Real.log |T|) := by gcongr; linarith
      _ = _ := by ring

end HorizontalEstimate

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- **Convergence of `∑_ρ m_ρ / |ρ|²`.** Over the zeros `ρ` of `ζ` in the open critical strip,
counted with multiplicity `m_ρ`, the series `∑_ρ m_ρ / |ρ|²` converges. -/
private theorem summable_mult_div_norm_sq :
    Summable (fun ρ : nontrivialZeros =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
  obtain ⟨C, hC⟩ := exists_sum_mult_le_log
  set m : ℂ → ℝ := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ) with hm
  set K : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-(9 / 2 : ℝ)) (9 / 2) with hK
  have hKfin : (K ∩ riemannZetaZeros).Finite :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite
  set B₀ : ℝ := ∑ ρ ∈ hKfin.toFinset, m ρ / ‖ρ‖ ^ 2 with hB₀
  set g : ℤ → ℝ := fun k => 8 * |C| * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) with hg
  have hgs : Summable g := (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
  have hg0 : ∀ k, 0 ≤ g k := fun k => by positivity
  have hf0 : ∀ ρ : nontrivialZeros, 0 ≤ m ρ / ‖(ρ : ℂ)‖ ^ 2 := fun ρ => by positivity
  refine summable_of_sum_le (c := B₀ + ∑' k, g k) hf0 (fun s => ?_)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ : nontrivialZeros => |(ρ : ℂ).im| ≤ 9 / 2)]
  refine add_le_add ?_ ?_
  · -- low zeros
    have hmap : ∑ ρ ∈ Finset.filter (fun ρ : nontrivialZeros => |(ρ : ℂ).im| ≤ 9 / 2) s,
        m ρ / ‖(ρ : ℂ)‖ ^ 2 =
        ∑ z ∈ (Finset.filter (fun ρ : nontrivialZeros => |(ρ : ℂ).im| ≤ 9 / 2) s).map
          (Function.Embedding.subtype _), m z / ‖z‖ ^ 2 := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun z _ _ => by positivity)
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hz
    have hρf := (Finset.mem_filter.mp hρ).2
    obtain ⟨hz0, hre0, hre1⟩ := ρ.2
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, hz0⟩
    simp only [hK, Complex.mem_reProdIm, Set.mem_Icc, Function.Embedding.coe_subtype]
    exact ⟨⟨hre0.le, hre1.le⟩, abs_le.mp hρf⟩
  · -- high zeros, grouped by the nearest integer to the imaginary part
    set sh := s.filter fun ρ : nontrivialZeros => ¬ |(ρ : ℂ).im| ≤ 9 / 2 with hsh
    set r : nontrivialZeros → ℤ := fun ρ => round (ρ : ℂ).im with hr
    rw [← Finset.sum_fiberwise_of_maps_to (t := sh.image r) (g := r)
      (fun ρ hρ => Finset.mem_image_of_mem r hρ)]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) (hgs.sum_le_tsum _ fun k _ => hg0 k)
    -- the fibre over `k`
    obtain ⟨ρ₀, hρ₀, hρ₀k⟩ := Finset.mem_image.mp hk
    have hwin : ∀ ρ ∈ sh.filter (fun ρ => r ρ = k), |(ρ : ℂ).im - k| ≤ 1 / 2 := by
      intro ρ hρ
      rw [← (Finset.mem_filter.mp hρ).2]
      exact abs_sub_round _
    have hk5 : (5 : ℝ) ≤ |(k : ℝ)| := by
      have h1 := hwin ρ₀ (Finset.mem_filter.mpr ⟨hρ₀, hρ₀k⟩)
      have h2 := (Finset.mem_filter.mp hρ₀).2
      push Not at h2
      have h3 : (4 : ℝ) < |(k : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (ρ₀ : ℂ).im k
        linarith
      have h4 : (4 : ℤ) < |k| := by exact_mod_cast h3
      have h5 : (5 : ℤ) ≤ |k| := h4
      exact_mod_cast h5
    have hkpos : (0 : ℝ) < |(k : ℝ)| := by linarith
    -- each term
    have hterm : ∀ ρ ∈ sh.filter (fun ρ => r ρ = k),
        m ρ / ‖(ρ : ℂ)‖ ^ 2 ≤ m ρ * (4 / |(k : ℝ)| ^ 2) := by
      intro ρ hρ
      have h1 := hwin ρ hρ
      have hnorm : |(k : ℝ)| / 2 ≤ ‖(ρ : ℂ)‖ := by
        have := Complex.abs_im_le_norm (ρ : ℂ)
        have := abs_sub_abs_le_abs_sub (k : ℝ) (ρ : ℂ).im
        rw [abs_sub_comm] at this
        linarith
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show 4 / |(k : ℝ)| ^ 2 = (( |(k : ℝ)| / 2) ^ 2)⁻¹ by field_simp; ring]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hnorm 2)
    calc ∑ ρ ∈ sh with r ρ = k, m ρ / ‖(ρ : ℂ)‖ ^ 2
        ≤ ∑ ρ ∈ sh with r ρ = k, m ρ * (4 / |(k : ℝ)| ^ 2) := Finset.sum_le_sum hterm
      _ = (∑ z ∈ (sh.filter fun ρ => r ρ = k).map (Function.Embedding.subtype _), m z) *
            (4 / |(k : ℝ)| ^ 2) := by rw [Finset.sum_map, Finset.sum_mul]; rfl
      _ ≤ (|C| * Real.log |(k : ℝ)|) * (4 / |(k : ℝ)| ^ 2) := by
          gcongr
          refine (hC k hk5 _ fun z hz => ?_).trans ?_
          · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hz
            obtain ⟨_, hre0, hre1⟩ := ρ.2
            exact ⟨hre0, hre1, hwin ρ hρ⟩
          · have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ |(k : ℝ)|)
            exact mul_le_mul_of_nonneg_right (le_abs_self C) this
      _ ≤ (|C| * (2 * Real.sqrt |(k : ℝ)|)) * (4 / |(k : ℝ)| ^ 2) := by
          gcongr
          exact log_le_two_sqrt hkpos
      _ = g k := by
          rw [hg]
          simp only
          rw [Real.sqrt_eq_rpow, Real.rpow_neg hkpos.le]
          have hk32 : |(k : ℝ)| ^ (3 / 2 : ℝ) = |(k : ℝ)| ^ 2 / |(k : ℝ)| ^ (1 / 2 : ℝ) := by
            rw [eq_div_iff (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hkpos]
            norm_num
          rw [hk32]
          field_simp
          ring


section Pairing

open Complex Set Filter
open scoped Topology

private lemma reflected_zero {w : ℂ} (hw : w ∈ nontrivialZeros) : 1 - w ∈ nontrivialZeros := by
  obtain ⟨hz, h0, h1⟩ := hw
  have hn : ∀ n : ℕ, w ≠ -n := by
    intro n h
    rw [h, neg_re, natCast_re] at h0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw1 : w ≠ 1 := by rintro rfl; simp at h1
  refine ⟨?_, by simp; linarith, by simp; linarith⟩
  rw [riemannZeta_one_sub hn hw1, hz, mul_zero]

private lemma order_reflected_ge {w : ℂ} (hw : w ∈ nontrivialZeros) :
    analyticOrderAt riemannZeta w ≤ analyticOrderAt riemannZeta (1 - w) := by
  obtain ⟨_, h0, h1⟩ := hw
  have hn : ∀ n : ℕ, w ≠ -n := by
    intro n h
    rw [h, neg_re, natCast_re] at h0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let f := fun z : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-z) * Gamma z * Complex.cos (Real.pi * z / 2)
  have ha : AnalyticAt ℂ f w := by
    have hb : (2 * Real.pi : ℂ) ∈ slitPlane := by
      rw [← Complex.ofReal_ofNat 2, ← ofReal_mul, ofReal_mem_slitPlane]; positivity
    have hcos : AnalyticAt ℂ (fun z : ℂ => Complex.cos (Real.pi * z / 2)) w :=
      Complex.analyticAt_cos.comp ((analyticAt_const.mul analyticAt_id).div analyticAt_const
        (by norm_num))
    exact ((analyticAt_const.mul (analyticAt_const.cpow analyticAt_id.neg hb)).mul
      (Complex.analyticAt_Gamma w hn)).mul hcos
  have he : riemannZeta ∘ (fun z : ℂ => 1 - z) =ᶠ[𝓝 w] fun z => f z * riemannZeta z := by
    filter_upwards [continuous_re.continuousAt.eventually (Ioo_mem_nhds h0 h1)] with z hz
    refine riemannZeta_one_sub (fun n h => ?_) (fun h => ?_)
    · have h' := hz.1
      rw [h, neg_re, natCast_re] at h'
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · have h' := hz.2
      simp [h] at h'
  have hr : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hd : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    rw [((hasDerivAt_id' w).const_sub 1).deriv]; simp
  have hw1 : w ≠ 1 := by rintro rfl; simp at h1
  rw [← analyticOrderAt_comp_of_deriv_ne_zero (f := riemannZeta) hr hd,
    analyticOrderAt_congr he, analyticOrderAt_fun_mul ha (analyticOn_riemannZeta w hw1)]
  exact le_add_self

private def reflectZero : nontrivialZeros ≃ nontrivialZeros where
  toFun w := ⟨1 - (w : ℂ), reflected_zero w.2⟩
  invFun w := ⟨1 - (w : ℂ), reflected_zero w.2⟩
  left_inv _ := Subtype.ext (sub_sub_cancel _ _)
  right_inv _ := Subtype.ext (sub_sub_cancel _ _)

private lemma reflectZero_mult (w : nontrivialZeros) :
    analyticOrderNatAt riemannZeta (reflectZero w : ℂ) =
      analyticOrderNatAt riemannZeta (w : ℂ) := by
  have h := order_reflected_ge (reflected_zero w.2)
  rw [sub_sub_cancel] at h
  exact congrArg ENat.toNat (le_antisymm h (order_reflected_ge w.2))

end Pairing

section SmallZeros

open Complex HurwitzZeta MeasureTheory Set

private lemma theta_nonneg {t : ℝ} (ht : 0 < t) : 1 ≤ evenKernel 0 t := by
  have h := hasSum_int_evenKernel 0 ht
  simpa using h.summable.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le) |>.trans_eq h.tsum_eq

private lemma modif_nonneg {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 ≤ r ∧ (hurwitzEvenFEPair 0).f_modif t = r := by
  rcases lt_trichotomy t 1 with h | rfl | h
  · have ht' : 1 < 1 / t := by rw [lt_one_div one_pos ht, div_one]; exact h
    have hi := one_div_pos.mpr ht
    refine ⟨(1 / t) ^ (1 / 2 : ℝ) * (evenKernel 0 (1 / t) - 1),
      mul_nonneg (by positivity) (sub_nonneg.mpr (theta_nonneg hi)), ?_⟩
    have he := (hurwitzEvenFEPair 0).hf_modif_FE _ hi
    rw [one_div_one_div, WeakFEPair.g_modif, Pi.add_apply,
      indicator_of_mem (mem_Ioi.mpr ht'), indicator_of_notMem (notMem_Ioo_of_ge ht'.le)] at he
    simpa [hurwitzEvenFEPair, ← evenKernel_eq_cosKernel_of_zero] using he
  · exact ⟨0, le_rfl, by simp [WeakFEPair.f_modif]⟩
  · refine ⟨evenKernel 0 t - 1, sub_nonneg.mpr (theta_nonneg ht), ?_⟩
    rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr h),
      indicator_of_notMem (notMem_Ioo_of_ge h.le)]
    simp [hurwitzEvenFEPair]

private noncomputable def thetaWeight (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s / 2 - 1) • (hurwitzEvenFEPair 0).f_modif t

private lemma thetaWeight_int (s : ℂ) : IntegrableOn (thetaWeight s) (Ioi 0) :=
  ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1

private lemma thetaWeight_integral (s : ℂ) :
    (∫ t in Ioi (0 : ℝ), thetaWeight s t) = 2 * completedRiemannZeta₀ s := by
  change (∫ t in Ioi (0 : ℝ), thetaWeight s t) = 2 * ((∫ t in Ioi (0 : ℝ), thetaWeight s t) / 2)
  ring

private lemma norm_thetaWeight_real (a : ℝ) :
    (∫ t in Ioi (0 : ℝ), ‖thetaWeight a t‖) = (2 * completedRiemannZeta₀ a).re := by
  rw [← thetaWeight_integral]
  refine Eq.trans ?_ (integral_re (thetaWeight_int (a : ℂ)))
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  obtain ⟨r, hr, h⟩ := modif_nonneg ht
  change ‖thetaWeight a t‖ = (thetaWeight a t).re
  rw [thetaWeight, h, smul_eq_mul, show (a : ℂ) / 2 - 1 = ((a / 2 - 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (le_of_lt ht), ← Complex.ofReal_mul, ofReal_re,
    Complex.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) hr)]

private lemma thetaWeight_pair {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) {t : ℝ} (ht : 0 < t) :
    ‖thetaWeight s t‖ + ‖thetaWeight (1 - s) t‖ ≤ ‖thetaWeight 2 t‖ + ‖thetaWeight (-1) t‖ := by
  simp only [thetaWeight, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  let a := (s / 2 - 1).re
  let b := ((1 - s) / 2 - 1).re
  have ha : a ≤ 0 := by simp [a]; linarith
  have hb : b ≤ 0 := by simp [b]; linarith
  have hab : a + b = ((-1 : ℂ) / 2 - 1).re := by simp [a, b]; ring
  rw [← hab, Real.rpow_add ht, show ((2 : ℂ) / 2 - 1).re = 0 by norm_num, Real.rpow_zero]
  change t ^ a + t ^ b ≤ _
  rcases le_total 1 t with h | h
  · nlinarith [Real.rpow_le_one_of_one_le_of_nonpos h ha,
      Real.rpow_le_one_of_one_le_of_nonpos h hb]
  · nlinarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h ha,
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h hb]

private lemma completed_two : completedRiemannZeta₀ 2 = (Real.pi : ℂ) / 6 - 1 / 2 := by
  have h := riemannZeta_eq_completedRiemannZeta₀ (s := 2) two_ne_zero
  rw [riemannZeta_two, show -(2 : ℂ) / 2 = -1 by norm_num, cpow_neg_one,
    div_self two_ne_zero, Complex.Gamma_one, mul_one] at h
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp at h
  linear_combination h / 12

private lemma completed_upper {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    ‖completedRiemannZeta₀ s‖ ≤ Real.pi / 6 - 1 / 2 := by
  have hi := integral_mono_ae ((thetaWeight_int s).norm.add (thetaWeight_int (1 - s)).norm)
    ((thetaWeight_int 2).norm.add (thetaWeight_int (-1)).norm)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => thetaWeight_pair h0 h1 ht)
  simp only [Pi.add_apply] at hi
  rw [integral_add (thetaWeight_int _).norm (thetaWeight_int _).norm,
    integral_add (thetaWeight_int _).norm (thetaWeight_int _).norm] at hi
  have he := norm_thetaWeight_real 2
  have he' := norm_thetaWeight_real (-1)
  rw [ofReal_ofNat, completed_two] at he
  rw [ofReal_neg, ofReal_one, show (-1 : ℂ) = 1 - 2 by norm_num,
    completedRiemannZeta₀_one_sub, completed_two] at he'
  rw [show (1 : ℂ) - 2 = -1 by norm_num] at he'
  have hn (z : ℂ) : 2 * ‖completedRiemannZeta₀ z‖ ≤ ∫ t in Ioi (0 : ℝ), ‖thetaWeight z t‖ := by
    have h := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) (thetaWeight z)
    rwa [thetaWeight_integral, norm_mul, Complex.norm_ofNat] at h
  have h := hn (1 - s)
  rw [completedRiemannZeta₀_one_sub] at h
  rw [he, he'] at hi
  norm_num [Complex.mul_re] at hi
  linarith [hn s]

private lemma zero_height_ge {s : ℂ} (hs : s ∈ nontrivialZeros) : 2 * Real.pi ≤ |s.im| := by
  obtain ⟨hz, h0, h1⟩ := hs
  have hs0 : s ≠ 0 := by rintro rfl; simp at h0
  have hsn : 1 - s ≠ 0 := sub_ne_zero.mpr (fun h => by rw [← h, one_re] at h1; linarith)
  have hg : Gamma (s / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n hn
    have hn' := congrArg Complex.re hn
    simp at hn'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := Complex.cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero) :
    (Real.pi : ℂ) ≠ 0 ∨ -s / 2 = 0)
  rw [riemannZeta_eq_completedRiemannZeta₀ hs0, div_eq_zero_iff] at hz
  have he := hz.resolve_right (mul_ne_zero hp hg)
  have heq : completedRiemannZeta₀ s * s * (1 - s) = 1 := by
    field_simp at he
    linear_combination he
  by_contra! h
  have hπ := Real.pi_lt_d2
  have hγ : s.im ^ 2 < (2 * 3.15 : ℝ) ^ 2 := by
    rw [← sq_abs]; gcongr; linarith
  have hbound : ‖s‖ * ‖1 - s‖ ≤ 41 := by
    have hs2 : ‖s‖ ^ 2 ≤ 41 := by rw [Complex.sq_norm, normSq_apply]; nlinarith
    have ht2 : ‖1 - s‖ ^ 2 ≤ 41 := by
      rw [Complex.sq_norm, normSq_apply]; simp; nlinarith
    nlinarith [sq_nonneg (‖s‖ - ‖1 - s‖)]
  have hl := congrArg norm heq
  rw [norm_mul, norm_mul, norm_one, mul_assoc] at hl
  have hU := mul_le_mul_of_nonneg_left hbound (norm_nonneg (completedRiemannZeta₀ s))
  linarith [completed_upper h0 h1, Real.pi_lt_d4]

end SmallZeros

section TailParameters

private lemma exp_lower {X : ℝ} (hX : 8.36 ≤ X) :
    40 * X ^ 2 ≤ Real.exp X ∧ 450 * X ≤ Real.exp X := by
  have h8 : 2900 ≤ Real.exp 8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71)
      (show 2.71 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 8
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have h1 : Real.exp X = Real.exp 8 * Real.exp (X - 8) := by rw [← Real.exp_add]; ring_nf
  rw [h1]
  have h2 := Real.add_one_le_exp (X - 8)
  have h3 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ X - 8 by linarith)
  constructor <;> nlinarith

private lemma tail_parameters {x : ℝ} (hx : Real.exp (5.69693 * 8.36 ^ 2) ≤ x) :
    1 ≤ x ∧ 8.36 ≤ bigX x ∧ 0 < delta x ∧ 3000 ≤ 2 / delta x ∧
    bigX x * delta x ≤ 1 / 120 ∧ Real.log (2 / delta x) ≤ bigX x - 1 / 10 ∧
    x ^ (-(1 / 4 : ℝ)) ≤ delta x ^ 2 ∧
    x ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-2 * bigX x) * delta x := by
  have hx1 : 1 ≤ x := (Real.one_le_exp (by positivity : (0 : ℝ) ≤ 5.69693 * 8.36 ^ 2)).trans hx
  have hx0 : 0 < x := by linarith
  have hlog := (Real.le_log_iff_exp_le hx0).mpr hx
  have hdn : 0 ≤ Real.log x / 5.69693 := div_nonneg (Real.log_nonneg hx1) (by norm_num)
  let X := bigX x
  have hX : 8.36 ≤ X := by
    unfold X bigX R
    rw [Real.le_sqrt (by norm_num) hdn, le_div_iff₀ (by norm_num : (0 : ℝ) < 5.69693)]
    linarith
  have hX2 : X ^ 2 = Real.log x / 5.69693 := Real.sq_sqrt hdn
  rw [eq_div_iff (by norm_num : (5.69693 : ℝ) ≠ 0)] at hX2
  have hL : 8 * X ≤ Real.log x := by nlinarith
  let a := Real.sqrt (2 * X / Real.pi)
  have ha : 20 / 9 ≤ a := by
    have hp := Real.pi_pos
    unfold a
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hp]
    linarith [Real.pi_lt_d2]
  have ha' : a ≤ 0.3 * X := by
    unfold a
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le (sq_nonneg (0.3 * X))]
  have hd : delta x = a / Real.exp X := by
    change a * Real.exp (-X) = _
    rw [Real.exp_neg, div_eq_mul_inv]
  have ha0 : 0 < a := by linarith
  have hd0 : 0 < delta x := by rw [hd]; positivity
  obtain ⟨h40, h450⟩ := exp_lower hX
  refine ⟨hx1, hX, hd0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hd0, hd, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
    linarith
  · rw [hd, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  · rw [hd, div_div_eq_mul_div, mul_comm, mul_div_assoc,
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have h : 2 / a ≤ 0.9 := by rw [div_le_iff₀ ha0]; linarith
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 / a)]
  · rw [Real.rpow_def_of_pos hx0]
    have he : Real.exp (-X) ≤ delta x := by
      change Real.exp (-X) ≤ a * Real.exp (-X)
      exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le he 2)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    linarith
  · rw [Real.rpow_def_of_pos hx0]
    change _ ≤ Real.exp (-2 * X) * (a * Real.exp (-X))
    rw [mul_left_comm, ← Real.exp_add]
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (show 1 ≤ a by linarith))
    rw [Real.exp_le_exp]
    linarith

private lemma count_margin {x : ℝ} (hx : Real.exp (5.69693 * 8.36 ^ 2) ≤ x) :
    (1 + 2 * delta x) ^ 3 * (1 + delta x) * Real.exp (-2 * bigX x) *
        ((2 / delta x) / Real.pi * Real.log (2 / delta x)) ≤ delta x - x ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨_, hX, hd, hW, hXd, hlog, hq, _⟩ := tail_parameters hx
  set d := delta x
  set X := bigX x
  have hX0 : 0 < X := by linarith
  have hd1 : d ≤ 1 / 1000 := by rw [le_div_iff₀ hd] at hW; linarith
  have he : Real.exp (-2 * X) * ((2 / d) / Real.pi) = d / X := by
    have hp := Real.pi_pos
    have hsq : d ^ 2 = 2 * X / Real.pi * Real.exp (-2 * X) := by
      change (Real.sqrt (2 * X / Real.pi) * Real.exp (-X)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      push_cast; ring_nf
    field_simp at hsq ⊢
    linarith
  have hcube : (1 + 2 * d) ^ 3 * (1 + d) ≤ 1 + 8 * d := by
    have h2 := mul_le_mul_of_nonneg_right hd1 hd.le
    have h3 := mul_le_mul_of_nonneg_right hd1 (sq_nonneg d)
    have h4 := mul_le_mul_of_nonneg_right hd1 (show 0 ≤ d ^ 3 by positivity)
    linarith
  have hl : 0 ≤ Real.log (2 / d) := Real.log_nonneg (by linarith)
  rw [← mul_assoc, mul_assoc _ (Real.exp _), he]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcube
    (div_nonneg hd.le hX0.le)) hl) ?_
  refine le_trans (mul_le_mul_of_nonneg_left hlog (by positivity)) ?_
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hX0]
  have h := mul_le_mul_of_nonneg_right hq hX0.le
  have h' := mul_le_mul_of_nonneg_left hXd hd.le
  linarith [sq_nonneg d]

end TailParameters

section Mass

open Filter Set MeasureTheory
open scoped Topology

private noncomputable def mult (w : nontrivialZeros) : ℝ :=
  analyticOrderNatAt riemannZeta (w : ℂ)

private noncomputable def ordinate (w : nontrivialZeros) : ℝ := |(w : ℂ).im|

private noncomputable def mass (W : ℝ) (w : nontrivialZeros) : ℝ :=
  mult w * min 1 (W ^ 2 / ordinate w ^ 2)

private lemma ordinate_lower (w : nontrivialZeros) : 1 < ordinate w :=
  lt_of_lt_of_le (by linarith [Real.pi_gt_three]) (zero_height_ge w.2)

private lemma integral_kernel {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => 2 / t ^ 3) (Ioi a) ∧
      (∫ t : ℝ in Ioi a, 2 / t ^ 3) = 1 / a ^ 2 := by
  have hd (t : ℝ) (ht : t ∈ Ici a) :
      HasDerivAt (fun u : ℝ => -(1 / u ^ 2)) (2 / t ^ 3) t := by
    have ht0 : 0 < t := ha.trans_le ht
    convert ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).pow 2)
      (pow_ne_zero _ ht0.ne')).neg using 1
    norm_num
    field_simp
  have hn (t : ℝ) (ht : t ∈ Ioi a) : 0 ≤ 2 / t ^ 3 := by have : 0 < t := ha.trans ht; positivity
  have hl : Tendsto (fun t : ℝ => -(1 / t ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)) |>.neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]; ring⟩

private lemma integral_log_kernel {a : ℝ} (ha : 3000 ≤ a) :
    IntegrableOn (fun t : ℝ => (Real.log t - 1) / t ^ 2) (Ioi a) ∧
      (∫ t : ℝ in Ioi a, (Real.log t - 1) / t ^ 2) = Real.log a / a := by
  have hd (t : ℝ) (ht : t ∈ Ici a) :
      HasDerivAt (fun u : ℝ => -(Real.log u / u)) ((Real.log t - 1) / t ^ 2) t := by
    have ht0 : 0 < t := lt_of_lt_of_le (by linarith : 0 < a) ht
    convert ((Real.hasDerivAt_log ht0.ne').div (hasDerivAt_id' t) ht0.ne').neg using 1
    field_simp
    ring
  have hn (t : ℝ) (ht : t ∈ Ioi a) : 0 ≤ (Real.log t - 1) / t ^ 2 := by
    have hat : a < t := ht
    refine div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hl : Tendsto (fun t : ℝ => -(Real.log t / t)) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]; ring⟩

private lemma mass_bound {W : ℝ} (hW : 3000 ≤ W)
    (hc : ∀ T : ℝ, 3000 ≤ T → ∀ F : Finset nontrivialZeros,
      (∀ w ∈ F, ordinate w < T) → ∑ w ∈ F, mult w ≤ T / Real.pi * (Real.log T - 1))
    (F : Finset nontrivialZeros) : ∑ w ∈ F, mass W w ≤ 2 * (W / Real.pi * Real.log W) := by
  classical
  have hW0 : 0 < W := by linarith
  let g := fun (w : nontrivialZeros) (t : ℝ) =>
    (Ioi (ordinate w)).indicator (fun u : ℝ => mult w * W ^ 2 * (2 / u ^ 3)) t
  have hg (w : nontrivialZeros) : IntegrableOn (g w) (Ioi W) := by
    exact ((integral_kernel hW0).1.const_mul (mult w * W ^ 2)).indicator measurableSet_Ioi
  have he (w : nontrivialZeros) : mass W w = ∫ t in Ioi W, g w t := by
    unfold g
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, integral_const_mul,
      (integral_kernel (lt_of_lt_of_le hW0 (le_max_left W (ordinate w)))).2]
    have ht : 0 < ordinate w := zero_lt_one.trans (ordinate_lower w)
    unfold mass
    rcases le_total W (ordinate w) with h | h
    · rw [max_eq_right h, min_eq_right ((div_le_one (by positivity)).mpr (by gcongr))]
      ring
    · rw [max_eq_left h, min_eq_left ((one_le_div (by positivity)).mpr (by gcongr))]
      field_simp
  have hmaj := (integral_log_kernel hW).1.const_mul (2 * W ^ 2 / Real.pi)
  simp_rw [he]
  rw [← integral_finsetSum F (fun w _ => hg w)]
  refine le_trans (integral_mono_ae (integrable_finsetSum _ (fun w _ => hg w)) hmaj ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hW0.trans ht
    have ht' : 3000 ≤ t := hW.trans (le_of_lt ht)
    let H := F.filter (fun w => ordinate w < t)
    have hsum : ∑ w ∈ F, g w t = (∑ w ∈ H, mult w) * W ^ 2 * (2 / t ^ 3) := by
      simp only [g, H, Finset.sum_mul, Finset.sum_filter, indicator, mem_Ioi, ite_mul, zero_mul]
    rw [hsum]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hc t ht' H (fun w hw => (Finset.mem_filter.mp hw).2)) (sq_nonneg W)) (by positivity)) ?_
    apply le_of_eq
    field_simp
  · rw [integral_const_mul, (integral_log_kernel hW).2]
    exact le_of_eq (by field_simp)

end Mass

section Majorant

open Complex

private noncomputable def major (x y : ℝ) (w : nontrivialZeros) : ℝ :=
  mult w * min (‖((w : ℂ) + 1) * ((w : ℂ) + 2)‖ * (delta x * x) ^ 2 *
      (y + 2 * (delta x * x)) ^ (w : ℂ).re)
    (4 * (y + 2 * (delta x * x)) ^ ((w : ℂ).re + 2)) /
      ‖(w : ℂ) * ((w : ℂ) + 1) * ((w : ℂ) + 2)‖

private lemma power_bound {x a b c : ℝ} (hx : 0 < x) (ha : 0 < a) (hc : 1 ≤ c)
    (hac : a ≤ x * c) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a ^ b ≤ x ^ (b - 1) * x * c ∧ a ^ (b + 2) ≤ x ^ (b - 1) * x ^ 3 * c ^ 3 := by
  have hc0 : 0 < c := by linarith
  have h : a ^ b ≤ x ^ (b - 1) * x * c := by
    rw [Real.rpow_sub_one hx.ne', div_mul_cancel₀ _ hx.ne']
    refine (Real.rpow_le_rpow ha.le hac hb0).trans ?_
    rw [Real.mul_rpow hx.le hc0.le]
    gcongr
    simpa using Real.rpow_le_rpow_of_exponent_le hc hb1
  refine ⟨h, ?_⟩
  rw [Real.rpow_add ha, Real.rpow_two]
  refine (mul_le_mul h (pow_le_pow_left₀ ha.le hac 2) (sq_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

private lemma min_kernel_bound {A B t x c d a b : ℝ}
    (ht : 0 < t) (hA : t ≤ A) (hB : t ^ 2 ≤ B)
    (hx : 0 < x) (hd : 0 < d) (hc : 1 ≤ c) (ha : 0 < a) (hac : a ≤ x * c)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    min (B * (d * x) ^ 2 * a ^ b) (4 * a ^ (b + 2)) / (A * B) ≤
      min 1 ((2 / d) ^ 2 / t ^ 2) * ((d * x) ^ 2 * x * c ^ 3) * (x ^ (b - 1) / t) := by
  have hc0 : 0 < c := by linarith
  have hA0 : 0 < A := ht.trans_le hA
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  obtain ⟨h1, h2⟩ := power_bound hx ha hc hac hb0 hb1
  rw [div_le_iff₀ (by positivity), min_mul_of_nonneg _ _ (by positivity),
    min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
  apply le_min
  · refine (min_le_left _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have h3 : c ≤ c ^ 3 := le_self_pow₀ hc (by norm_num)
    calc B * (d * x) ^ 2 * (x ^ (b - 1) * x * c)
        = 1 * ((d * x) ^ 2 * x * c) * (x ^ (b - 1) / t) * (t * B) := by field_simp
      _ ≤ _ := by gcongr
  · refine (min_le_right _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
    calc 4 * (x ^ (b - 1) * x ^ 3 * c ^ 3)
        = ((2 / d) ^ 2 / t ^ 2) * ((d * x) ^ 2 * x * c ^ 3) * (x ^ (b - 1) / t) *
            (t * t ^ 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr

private lemma major_le_mass {x y : ℝ} (hx : Real.exp (5.69693 * 8.36 ^ 2) ≤ x)
    (hy : y = x ∨ y = x - 2 * (delta x * x)) (w : nontrivialZeros) :
    major x y w ≤ mass (2 / delta x) w * ((delta x * x) ^ 2 * x * (1 + 2 * delta x) ^ 3) *
      (x ^ ((w : ℂ).re - 1) / ordinate w) := by
  obtain ⟨hx1, _, hd, _, _⟩ := tail_parameters hx
  have hx0 : 0 < x := by linarith
  have htw : 0 < ordinate w := zero_lt_one.trans (ordinate_lower w)
  have hA : ordinate w ≤ ‖(w : ℂ)‖ := abs_im_le_norm _
  have hB : ordinate w ^ 2 ≤ ‖((w : ℂ) + 1) * ((w : ℂ) + 2)‖ := by
    rw [sq, norm_mul]
    exact mul_le_mul (by simpa [ordinate] using abs_im_le_norm ((w : ℂ) + 1))
      (by simpa [ordinate] using abs_im_le_norm ((w : ℂ) + 2)) htw.le (norm_nonneg _)
  have ha : 0 < y + 2 * (delta x * x) := by rcases hy with rfl | rfl <;> nlinarith
  have hac : y + 2 * (delta x * x) ≤ x * (1 + 2 * delta x) := by
    rcases hy with rfl | rfl <;> nlinarith
  unfold major mass
  rw [mul_assoc (w : ℂ), norm_mul (w : ℂ), mul_div_assoc,
    mul_assoc (mult w), mul_assoc (mult w)]
  exact mul_le_mul_of_nonneg_left (min_kernel_bound htw hA hB hx0 hd (by linarith) ha hac
    w.2.2.1.le w.2.2.2.le) (Nat.cast_nonneg _)

private lemma power_le_tangent
    (hzfr : ∀ s : ℂ, 2 * Real.pi ≤ |s.im| →
      1 - 1 / (5.69693 * Real.log |s.im|) ≤ s.re → riemannZeta s ≠ 0)
    {x : ℝ} (hx : Real.exp (5.69693 * 8.36 ^ 2) ≤ x) (w : nontrivialZeros) :
    x ^ ((w : ℂ).re - 1) / ordinate w ≤ Real.exp (-2 * bigX x) := by
  have hx1 := (tail_parameters hx).1
  have hx0 : 0 < x := by linarith
  have hb : (w : ℂ).re < 1 - 1 / (5.69693 * Real.log (ordinate w)) :=
    lt_of_not_ge fun h => hzfr w (zero_height_ge w.2) h w.2.1
  have ht : 0 < ordinate w := zero_lt_one.trans (ordinate_lower w)
  have hL := Real.log_pos (ordinate_lower w)
  have hX : bigX x ^ 2 = Real.log x / 5.69693 := Real.sq_sqrt
    (div_nonneg (Real.log_nonneg hx1) (by norm_num : (0 : ℝ) ≤ 5.69693))
  rw [Real.rpow_def_of_pos hx0, div_le_iff₀ ht]
  nth_rw 1 [← Real.exp_log ht]
  rw [← Real.exp_add, Real.exp_le_exp]
  calc Real.log x * ((w : ℂ).re - 1)
      ≤ Real.log x * (-(1 / (5.69693 * Real.log (ordinate w)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.log_nonneg hx1)
    _ = -(bigX x ^ 2) / Real.log (ordinate w) := by rw [hX]; ring
    _ ≤ _ := by rw [div_le_iff₀ hL]; nlinarith [sq_nonneg (bigX x - Real.log (ordinate w))]

end Majorant

section PairedSum

private lemma ordinate_reflect (w : nontrivialZeros) : ordinate (reflectZero w) = ordinate w := by
  change |(1 - (w : ℂ)).im| = |(w : ℂ).im|
  simp

private lemma mass_reflect (W : ℝ) (w : nontrivialZeros) :
    mass W (reflectZero w) = mass W w := by
  simp only [mass, mult, ordinate_reflect, reflectZero_mult]

private lemma paired_powers
    (hzfr : ∀ s : ℂ, 2 * Real.pi ≤ |s.im| →
      1 - 1 / (5.69693 * Real.log |s.im|) ≤ s.re → riemannZeta s ≠ 0)
    {x : ℝ} (hx : Real.exp (5.69693 * 8.36 ^ 2) ≤ x) (w : nontrivialZeros) :
    x ^ ((w : ℂ).re - 1) / ordinate w +
        x ^ ((reflectZero w : ℂ).re - 1) / ordinate (reflectZero w) ≤
      (1 + delta x) * Real.exp (-2 * bigX x) := by
  obtain ⟨hx1, _, _, _, _, _, _, hδ⟩ := tail_parameters hx
  have hl (v : nontrivialZeros) (hv : (v : ℂ).re ≤ 1 / 2) :
      x ^ ((v : ℂ).re - 1) / ordinate v ≤ Real.exp (-2 * bigX x) * delta x := by
    refine le_trans ?_ hδ
    exact (div_le_self (by positivity) (ordinate_lower v).le).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  rw [add_mul, one_mul, mul_comm (delta x)]
  rcases le_total (w : ℂ).re (1 / 2) with h | h
  · rw [add_comm]
    exact add_le_add (power_le_tangent hzfr hx _) (hl w h)
  · exact add_le_add (power_le_tangent hzfr hx _) (hl _ (by
      change (1 - (w : ℂ)).re ≤ 1 / 2
      simp; linarith))

private lemma major_from_count
    (hc : ∀ T : ℝ, 3000 ≤ T → ∀ F : Finset nontrivialZeros,
      (∀ w ∈ F, ordinate w < T) → ∑ w ∈ F, mult w ≤ T / Real.pi * (Real.log T - 1))
    (hzfr : ∀ s : ℂ, 2 * Real.pi ≤ |s.im| →
      1 - 1 / (5.69693 * Real.log |s.im|) ≤ s.re → riemannZeta s ≠ 0)
    {x : ℝ} (hx : Real.exp (5.69693 * 8.36 ^ 2) ≤ x) {y : ℝ}
    (hy : y = x ∨ y = x - 2 * (delta x * x)) :
    ∑' w : nontrivialZeros, major x y w ≤
      (delta x * x) ^ 2 * x * (delta x - x ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨hx1, _, hd, hW, _, _, hq, _⟩ := tail_parameters hx
  let W := 2 / delta x
  let A := (delta x * x) ^ 2 * x * (1 + 2 * delta x) ^ 3
  let B := (1 + delta x) * Real.exp (-2 * bigX x)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hm (w : nontrivialZeros) : 0 ≤ mass W w := by unfold mass mult; positivity
  have hsum : Summable (mass W) := summable_of_sum_le hm (mass_bound hW hc)
  have hm' : ∑' w, mass W w ≤ 2 * (W / Real.pi * Real.log W) :=
    le_of_tendsto hsum.hasSum (Filter.Eventually.of_forall (mass_bound hW hc))
  by_cases hs : Summable (major x y)
  · have hs' : Summable (fun w => major x y (reflectZero w)) :=
      hs.comp_injective reflectZero.injective
    have hpair (w : nontrivialZeros) :
        major x y w + major x y (reflectZero w) ≤ mass W w * A * B := by
      refine (add_le_add (major_le_mass hx hy w) (major_le_mass hx hy (reflectZero w))).trans ?_
      rw [mass_reflect, ← mul_add]
      exact mul_le_mul_of_nonneg_left (paired_powers hzfr hx w) (mul_nonneg (hm _) hA)
    have ht := (hs.add hs').tsum_le_tsum hpair ((hsum.mul_right A).mul_right B)
    rw [hs.tsum_add hs', reflectZero.tsum_eq (major x y), tsum_mul_right, tsum_mul_right] at ht
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
    rw [two_mul]
    refine ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm' hA) hB).trans ?_)
    have hM := mul_le_mul_of_nonneg_left (count_margin hx)
      (show 0 ≤ 2 * ((delta x * x) ^ 2 * x) by positivity)
    unfold W A B
    convert hM using 1 <;> ring
  · rw [tsum_eq_zero_of_not_summable hs]
    have hd1 : delta x ≤ 1 := by rw [le_div_iff₀ hd] at hW; linarith
    have hh : 0 ≤ delta x - x ^ (-(1 / 4 : ℝ)) := by nlinarith
    exact mul_nonneg (by positivity) hh

end PairedSum

section ArgumentVariation

open Complex MeasureTheory Set Filter
open scoped Topology Interval

private lemma recover_exponential {f g : ℝ → ℂ} {a b : ℝ}
    (hg : ∀ x ∈ Icc a b, ∀ᶠ z in 𝓝 x, ContinuousAt g z)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f x * g x) x) :
    ContinuousOn (fun x => ∫ u in a..x, g u) (Icc a b) ∧
    ∀ x ∈ Icc a b, f x = f a * Complex.exp (∫ u in a..x, g u) := by
  let G := fun x => ∫ u in a..x, g u
  have hc : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).self_of_nhds.continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt G (g x) x := by
    have hi : IntervalIntegrable g volume a x := ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hx.1]; exact hc.mono (Icc_subset_Icc_right hx.2))
    obtain ⟨s, hs, ho, hxs⟩ := mem_nhds_iff.mp (hg x hx)
    exact intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousAt.stronglyMeasurableAtFilter ho (fun _ h => hs h) x hxs) (hg x hx).self_of_nhds
  have he (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (fun x => f x * Complex.exp (-G x)) 0 x := by
    convert (hf x hx).mul (hd x hx).neg.cexp using 1
    ring
  refine ⟨fun x hx => (hd x hx).continuousAt.continuousWithinAt, fun x hx => ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
    (f := fun x => f x * Complex.exp (-G x)) (f' := fun _ => 0) (by
      rw [uIcc_of_le hx.1]
      exact fun y hy => he y (Icc_subset_Icc_right hx.2 hy)) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, G, intervalIntegral.integral_same, neg_zero,
    Complex.exp_zero, mul_one, Complex.exp_neg] at h
  rw [← sub_eq_zero.mp h.symm, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]

private lemma phase_zeros (c : ℂ) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    ∃ r ∈ Icc 0 Real.pi, ∀ j : ℕ,
      (c * Complex.exp (↑(d * (r + j * Real.pi) : ℝ) * I)).re = 0 := by
  let f := fun r : ℝ => (c * Complex.exp (↑(d * r : ℝ) * I)).re
  have he : Complex.exp ((d : ℂ) * Real.pi * I) = -1 := by
    rcases hd with rfl | rfl <;> simp [Complex.exp_neg]
  have hf : f Real.pi = -f 0 := by simp [f, he]
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨r, hr, h⟩ := intermediate_value_uIcc (f := f) (a := 0) (b := Real.pi) hc.continuousOn
    (show (0 : ℝ) ∈ [[f 0, f Real.pi]] by rw [hf]; rcases le_total (f 0) 0 with h | h <;>
      simp [h])
  rw [uIcc_of_le Real.pi_pos.le] at hr
  refine ⟨r, hr, fun j => ?_⟩
  induction j with
  | zero => simpa [f] using h
  | succ j ih =>
    rw [show d * (r + ↑(j + 1 : ℕ) * Real.pi) = d * (r + j * Real.pi) + d * Real.pi by
      push_cast; ring, ofReal_add, add_mul, Complex.exp_add, ofReal_mul d Real.pi, he]
    simpa only [mul_neg_one, mul_neg, mul_one, neg_re, neg_eq_zero] using ih

private lemma argument_bound {f g : ℝ → ℂ} {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hg : ∀ x ∈ Icc a b, ∀ᶠ z in 𝓝 x, ContinuousAt g z)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f x * g x) x)
    (hcount : ∀ F : Finset ℝ, (∀ x ∈ F, x ∈ Icc a b ∧ (f x).re = 0) → (F.card : ℝ) ≤ B) :
    |(∫ x in a..b, g x).im| ≤ (B + 1) * Real.pi := by
  classical
  obtain ⟨hc, he⟩ := recover_exponential hg hf
  let G := fun x => ∫ t in a..x, g t
  by_contra! h
  obtain ⟨d, hd, hd'⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ d * (G b).im = |(G b).im| := by
    rcases le_total 0 (G b).im with ht | ht
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg ht]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos ht]⟩
  obtain ⟨r, hr, hrz⟩ := phase_zeros (f a) hd
  let S := Finset.range (⌊B⌋₊ + 1)
  have hpt (j : ℕ) (hj : j ∈ S) : ∃ t ∈ Icc a b, d * (G t).im = r + j * Real.pi := by
    have hj' : (j : ℝ) ≤ B := (show (j : ℝ) ≤ ⌊B⌋₊ by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans (Nat.floor_le hB)
    apply intermediate_value_Icc hab (f := fun t => d * (G t).im)
      (continuousOn_const.mul (continuous_im.comp_continuousOn hc))
    rw [hd', show G a = 0 by simp [G], zero_im, mul_zero]
    exact ⟨by nlinarith [hr.1, Real.pi_pos, Nat.cast_nonneg (α := ℝ) j],
      by change _ ≤ |(∫ x in a..b, g x).im|; nlinarith [hr.2, Real.pi_pos]⟩
  choose t ht ht' using hpt
  let q := fun j : S => t j j.property
  have hi : Function.Injective q := by
    intro i j heq
    have hi := ht' i i.property
    change d * (G (q i)).im = _ at hi
    rw [heq, show q j = _ from rfl, ht' j j.property] at hi
    exact Subtype.ext (by
      exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero (add_left_cancel hi)).symm)
  have hest := hcount (Finset.univ.image q) (by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have hq : q j ∈ Icc a b := ht _ _
    have hti : (G (q j)).im = d * (r + (j : ℕ) * Real.pi) := by
      rw [← ht' j j.property, ← mul_assoc, show d * d = 1 by rcases hd with rfl | rfl <;> norm_num,
        one_mul]
    refine ⟨hq, ?_⟩
    rw [he (q j) hq]
    change (f a * Complex.exp (G (q j))).re = 0
    conv_lhs => enter [1, 2, 1]; rw [← Complex.re_add_im (G (q j))]
    rw [Complex.exp_add, hti, ← ofReal_exp, mul_left_comm, Complex.re_ofReal_mul, hrz, mul_zero])
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_coe,
    Finset.card_range] at hest
  exact (Nat.lt_floor_add_one B).not_ge (by push_cast at hest; exact hest)

end ArgumentVariation

section Growth

open Complex MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted
open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry1Powersum

private lemma bernoulli_third_bound (x : ℝ) : ‖bernoulliKernel (2 * 1 + 1) x‖ ≤ 4 := by
  have he : bernoulliKernel (2 * 1 + 1) x =
      Int.fract x ^ 3 - 3 / 2 * Int.fract x ^ 2 + 1 / 2 * Int.fract x := by
    norm_num [bernoulliKernel, bernoulliFun, Polynomial.bernoulli, Finset.sum_range_succ,
      Polynomial.eval_monomial, bernoulli_one, bernoulli_two,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1), bernoulli'_three]
    ring
  rw [he, Real.norm_eq_abs, abs_le]
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  constructor <;> nlinarith [pow_le_one₀ h0 h1.le (n := 3), pow_nonneg h0 3]

private lemma crude_growth {s : ℂ} {T : ℝ} (hT : 3000 ≤ T) (hr : -3 / 2 ≤ s.re)
    (hi : 1 ≤ |s.im|) (hn : ‖s‖ ≤ T + 6) : ‖riemannZeta s‖ ≤ 100 * T ^ 3 := by
  have hne : s ≠ 1 := fun h => by norm_num [h] at hi
  have h2 {z : ℂ} (hz : z.re ≤ 3) : ‖chapter7NatCpow 2 z‖ ≤ 8 := by
    rw [norm_chapter7NatCpow two_pos]
    norm_num
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hz).trans (by norm_num)
  have h₁ : ‖chapter7PowerSum (-s) 2‖ ≤ 9 := by
    rw [chapter7PowerSum, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by norm_num)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_chapter7NatCpow one_pos, Nat.cast_one, Real.one_rpow]
    linarith [h2 (z := -s) (by simp; linarith)]
  have h₂ : ‖chapter7NatCpow 2 (-s + 1) / (-s + 1)‖ ≤ 8 := by
    rw [norm_div]
    have h1 : 1 ≤ ‖-s + 1‖ := le_trans (by simpa using hi) (abs_im_le_norm _)
    exact (div_le_self (norm_nonneg _) h1).trans (h2 (by simp; linarith))
  have h₃ : ‖chapter7NatCpow 2 (-s) / 2‖ ≤ 4 := by
    rw [norm_div, Complex.norm_ofNat]; linarith [h2 (z := -s) (by simp; linarith)]
  have h₄ : ‖chapter7Entry1Term (-s) 2 0‖ ≤ 2 * T := by
    norm_num [chapter7Entry1Term, chapter7FallingGammaRatio, bernoulli_two]
    nlinarith [h2 (z := -s - 2 + 1) (by simp; linarith), norm_nonneg s]
  have h₅ : ‖powerSumRemainderFactor 1 (-s)‖ ≤ (2 * T) ^ 3 := by
    have hp : powerSumRemainderFactor 1 (-s) = -s * (-s - 1) * (-s - 2) / 6 := by
      simp [powerSumRemainderFactor_eq, chapter7FallingGammaRatio, Finset.prod_range_succ,
        Nat.factorial]
    have ha : ‖-s - 1‖ ≤ 2 * T := (norm_sub_le _ _).trans (by simp; linarith)
    have hb : ‖-s - 2‖ ≤ 2 * T := (norm_sub_le _ _).trans (by simp; linarith)
    rw [hp, norm_div, norm_mul, norm_mul, norm_neg]
    refine (div_le_self (by positivity) (by norm_num : 1 ≤ ‖(6 : ℂ)‖)).trans ?_
    rw [pow_succ, sq]; gcongr; linarith
  have h₆ := norm_powerSumTail_le bernoulli_third_bound hr
  have hu : ‖powerSumRemainderFactor 1 (-s) * powerSumTail 1 (-s) 2‖ ≤ (2 * T) ^ 3 * (2 * 4) := by
    rw [norm_mul]; gcongr
  rw [riemannZeta_eq_expansion hne (by linarith)]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)) hu).trans ?_)
  nlinarith [show T ≤ T ^ 3 from le_self_pow₀ (by linarith) (by norm_num)]

end Growth

section JensenSegment

open Complex Metric Set Filter
open scoped Topology

private lemma real_zeta_pos {s : ℂ} (hs : 2 ≤ s.re) : 1 / 3 ≤ (riemannZeta s).re := by
  have h := (Complex.abs_re_le_norm _).trans (norm_riemannZeta_sub_one_le hs)
  rw [sub_re, one_re] at h
  nlinarith [neg_le_abs ((riemannZeta s).re - 1), Real.pi_lt_d2, Real.pi_pos]

private lemma jensen_card {f : ℂ → ℂ} {M : ℝ} (hM : 1 ≤ M)
    (ha : AnalyticOnNhd ℂ f (closedBall 2 (7 / 2))) (h0 : 2 / 3 ≤ ‖f 2‖)
    (hb : ∀ z ∈ sphere 2 (7 / 2), ‖f z‖ ≤ M) (F : Finset ℂ)
    (hF : ∀ z ∈ F, z ∈ closedBall (2 : ℂ) 3 ∧ f z = 0) :
    (F.card : ℝ) ≤ Real.log (M / ‖f 2‖) / Real.log (7 / 2 / 3) := by
  classical
  have hf : f 2 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := 2) (r := 3) (R := 7 / 2) (M := M)
    (by norm_num) (by norm_num) hM (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2)]) hf
    (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2)])
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hJ
  let D := MeromorphicOn.divisor f (closedBall 2 3)
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  have ha' := ha.mono (closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 7 / 2))
  have hn : ∀ z, 0 ≤ D z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha'
  have hp (z : ℂ) (hz : z ∈ F) : 1 ≤ D z := by
    obtain ⟨hz', he⟩ := hF z hz
    have ht := ha'.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected
      (mem_closedBall_self (by norm_num)) hz'
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hf)]; simp)
    have hne := analyticOrderAt_ne_zero.mpr ⟨ha' z hz', he⟩
    rw [← Nat.cast_analyticOrderNatAt ht] at hne
    have hpos := Nat.one_le_iff_ne_zero.mpr (show analyticOrderNatAt f z ≠ 0 from
      fun h => hne (by simp [h]))
    unfold D
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha' hz', ← Nat.cast_analyticOrderNatAt ht]
    simpa using (show (1 : ℤ) ≤ analyticOrderNatAt f z by exact_mod_cast hpos)
  refine le_trans ?_ hJ
  rw [finsum_eq_sum_of_support_subset D (s := F ∪ hfin.toFinset)
    (by intro z hz; simp only [Finset.coe_union, Finite.coe_toFinset]; exact Or.inr hz)]
  have hcard : (F.card : ℤ) ≤ ∑ z ∈ F, D z := by simpa using Finset.sum_le_sum hp
  exact_mod_cast hcard.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun z _ _ => hn z))

private lemma horizontal_count {t : ℝ} (ht : 3000 ≤ |t|) (F : Finset ℝ)
    (hF : ∀ x ∈ F, x ∈ Icc (-1 : ℝ) 2 ∧ (riemannZeta (x + t * I)).re = 0) :
    (F.card : ℝ) ≤ 7 * (6 + 3 * Real.log |t|) := by
  classical
  let g := fun z : ℂ => riemannZeta (z + t * I)
  let f := fun z : ℂ => g z + starRingEnd ℂ (g (starRingEnd ℂ z))
  have ht' : 0 < |t| := by linarith
  have hzc (z : ℂ) (hz : z ∈ closedBall (2 : ℂ) (7 / 2)) :
      starRingEnd ℂ z ∈ closedBall (2 : ℂ) (7 / 2) := by
    simpa [mem_closedBall, dist_eq_norm, map_ofNat] using
      (show ‖starRingEnd ℂ (z - 2)‖ ≤ 7 / 2 from by
        rw [RCLike.norm_conj]; exact (dist_eq_norm z 2) ▸ mem_closedBall.mp hz)
  have hb (z : ℂ) (hz : z ∈ closedBall (2 : ℂ) (7 / 2)) :
      1 ≤ |(z + t * I).im| ∧ ‖g z‖ ≤ 100 * |t| ^ 3 := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hi := (abs_im_le_norm _).trans hz
    have hr := (abs_re_le_norm _).trans hz
    norm_num at hi hr
    have h1 : 1 ≤ |(z + t * I).im| := by
      simp
      have := abs_sub_abs_le_abs_sub t (z.im + t)
      rw [show t - (z.im + t) = -z.im by ring, abs_neg] at this
      linarith
    refine ⟨h1, crude_growth ht (by simp; linarith [(abs_le.mp hr).1]) h1 ?_⟩
    refine (norm_add_le _ _).trans ?_
    have h := norm_le_norm_sub_add z 2
    norm_num at h ⊢
    linarith
  have hd (z : ℂ) (hz : z ∈ closedBall (2 : ℂ) (7 / 2)) : AnalyticAt ℂ g z := by
    have hd : AnalyticAt ℂ (fun z : ℂ => z + t * I) z := analyticAt_id.add analyticAt_const
    exact (analyticOn_riemannZeta _ (by
      intro h
      have h' := (hb z hz).1
      rw [mem_singleton_iff] at h
      norm_num [h] at h')).comp hd
  have ha : AnalyticOnNhd ℂ f (closedBall 2 (7 / 2)) := by
    intro z hz
    have h := hd _ (hzc z hz)
    refine (hd _ hz).add ?_
    suffices ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ (starRingEnd ℂ ∘ g ∘ starRingEnd ℂ) y from
      analyticAt_iff_eventually_differentiableAt.mpr this
    have hcc : ContinuousAt (starRingEnd ℂ) z := Complex.isometry_conj.continuous.continuousAt
    filter_upwards [hcc.eventually h.eventually_analyticAt]
      with y hy
    simpa using hy.differentiableAt.conj_conj
  have hl : 2 / 3 ≤ ‖f 2‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp only [f, g, add_re, conj_re, map_ofNat]
    linarith [real_zeta_pos (s := 2 + t * I) (by simp)]
  have hM : 1 ≤ 200 * |t| ^ 3 := by nlinarith [one_le_pow₀ (by linarith : 1 ≤ |t|) (n := 3)]
  have hJ := jensen_card hM ha hl (fun z hz => by
    have hm := sphere_subset_closedBall hz
    refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_conj]
    linarith [(hb z hm).2, (hb _ (hzc z hm)).2])
    (F.image Complex.ofReal) (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨⟨h1, h2⟩, he⟩ := hF x hx
      constructor
      · rw [mem_closedBall, dist_eq_norm, ← ofReal_ofNat 2, ← ofReal_sub, norm_real,
          Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp only [f, Complex.conj_ofReal]
        apply Complex.ext <;> simp [g, he])
  rw [Finset.card_image_of_injective _ Complex.ofReal_injective] at hJ
  have hq : 1 / 7 ≤ Real.log (7 / 2 / 3) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (7 / 2 / 3)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hl' : Real.log (200 * |t| ^ 3 / ‖f 2‖) ≤ 6 + 3 * Real.log |t| := by
    have hn : 0 < ‖f 2‖ := by linarith
    have h300 : Real.log 300 ≤ 6 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
        (show 2.7 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 6
      rw [← Real.exp_nat_mul] at h
      norm_num at h; linarith
    refine le_trans (Real.log_le_log (by positivity) (show 200 * |t| ^ 3 / ‖f 2‖ ≤
        300 * |t| ^ 3 by rw [div_le_iff₀ hn]; nlinarith [show 0 < |t| ^ 3 by positivity])) ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; linarith
  rw [le_div_iff₀ (by linarith : 0 < Real.log (7 / 2 / 3))] at hJ
  nlinarith [Nat.cast_nonneg (α := ℝ) F.card]

end JensenSegment

section DigammaReal

open Complex Filter
open scoped Topology

private lemma re_digamma_term (s : ℂ) (hs : s.re = 2) (j : ℕ) :
    (digammaSeriesTerm j s).re = (j + 1 : ℝ)⁻¹ -
      (j + 2 : ℝ) / ((j + 2 : ℝ) ^ 2 + s.im ^ 2) := by
  rw [digammaSeriesTerm, one_div, one_div, sub_re, ← ofReal_natCast, ← ofReal_one,
    ← ofReal_add, ← ofReal_inv, ofReal_re, Complex.inv_re]
  simp only [normSq_apply, add_im, add_re, ofReal_im, ofReal_re, zero_add, hs, sq]

private lemma re_inv_sum_lower (t : ℝ) (n : ℕ) :
    Real.log (((n : ℝ) + 2) ^ 2 + t ^ 2) / 2 - Real.log (4 + t ^ 2) / 2 -
        (1 - (n + 1 : ℝ)⁻¹) / 2 ≤
      ∑ j ∈ Finset.range n, (j + 2 : ℝ) / ((j + 2 : ℝ) ^ 2 + t ^ 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    let u := (n : ℝ) + 2
    have hu : 2 ≤ u := by simp [u]
    have hu' : 0 < u - 1 := by linarith
    have h : 0 < u := by linarith
    have hl := Real.log_le_sub_one_of_pos
      (show 0 < ((u + 1) ^ 2 + t ^ 2) / (u ^ 2 + t ^ 2) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hl
    have hr : ((u + 1) ^ 2 + t ^ 2) / (u ^ 2 + t ^ 2) - 1 =
        2 * (u / (u ^ 2 + t ^ 2)) + 1 / (u ^ 2 + t ^ 2) := by field_simp; ring
    have hq : 1 / (u ^ 2 + t ^ 2) ≤ (u - 1)⁻¹ - u⁻¹ := by
      rw [show (u - 1)⁻¹ - u⁻¹ = 1 / ((u - 1) * u) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [hr] at hl
    rw [show (n : ℝ) + 1 + 2 = u + 1 by unfold u; ring,
      show (n : ℝ) + 1 + 1 = u by unfold u; ring]
    rw [show (n : ℝ) + 1 = u - 1 by unfold u; ring] at ih
    unfold u at *
    linarith

private lemma re_digamma_two {s : ℂ} (hs : s.re = 2) :
    (digamma s).re ≤ Real.log (2 + |s.im|) + 1 / 2 := by
  have he := Complex.hasSum_digamma_series s (by linarith)
  have h := (Complex.hasSum_re he).tendsto_sum_nat
  have hu := le_of_tendsto h (b := Real.eulerMascheroniConstant + Real.log (2 + |s.im|) + 1 / 2) (by
    filter_upwards with n
    simp only [re_digamma_term s hs, Finset.sum_sub_distrib]
    have hsum : ∑ j ∈ Finset.range n, (j + 1 : ℝ)⁻¹ = (harmonic n : ℝ) := by
      simp [harmonic]
    have hh := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
    rw [Real.eulerMascheroniSeq] at hh
    have h1 : 2 * Real.log (n + 1 : ℝ) ≤ Real.log (((n : ℝ) + 2) ^ 2 + s.im ^ 2) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ← Real.log_pow (n := 2)]
      push_cast
      exact Real.log_le_log (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : Real.log (4 + s.im ^ 2) ≤ 2 * Real.log (2 + |s.im|) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ← Real.log_pow (n := 2)]
      push_cast
      exact Real.log_le_log (by positivity) (by nlinarith [sq_abs s.im, abs_nonneg s.im])
    rw [hsum]
    linarith [re_inv_sum_lower s.im n, show 0 ≤ (n + 1 : ℝ)⁻¹ by positivity])
  rw [add_re, ofReal_re] at hu
  linarith

private lemma tan_two_re {s : ℂ} (hs : s.re = 2) :
    (Complex.tan (Real.pi * s / 2)).re = 0 := by
  let z := (Real.pi : ℂ) * s / 2
  have he : starRingEnd ℂ z = -z + 2 * Real.pi := by
    apply Complex.ext <;> simp only [conj_re, conj_im, z, div_ofNat_re, div_ofNat_im, mul_re,
      mul_im, ofReal_re, ofReal_im, hs, neg_re, neg_im, add_re, add_im,
      show (2 : ℂ).re = 2 by norm_num,
      show (2 : ℂ).im = 0 by norm_num] <;> ring
  have h : starRingEnd ℂ (Complex.tan z) = -Complex.tan z := by
    rw [← Complex.tan_conj, he, two_mul, ← add_assoc, Complex.tan_add_pi, Complex.tan_add_pi,
      Complex.tan_neg]
  have h' := congrArg Complex.re h
  rw [conj_re, neg_re] at h'
  change (Complex.tan z).re = 0
  linarith

end DigammaReal

section EdgeArguments

open Complex Filter MeasureTheory Set
open scoped Topology Interval

private lemma arg_zeta {p : ℝ → ℂ} {d : ℂ} (hp : ∀ t : ℝ, HasDerivAt p d t)
    {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hn : ∀ t ∈ Icc a b, p t ≠ 1 ∧ riemannZeta (p t) ≠ 0)
    (hc : ∀ F : Finset ℝ, (∀ t ∈ F, t ∈ Icc a b ∧ (riemannZeta (p t)).re = 0) →
      (F.card : ℝ) ≤ B) :
    |(d * ∫ t in a..b, logDeriv riemannZeta (p t)).im| ≤ (B + 1) * Real.pi := by
  rw [← intervalIntegral.integral_const_mul]
  refine argument_bound (f := fun t => riemannZeta (p t)) hab hB ?_ ?_ hc
  · intro t ht
    have h := analyticOn_riemannZeta _ (hn t ht).1
    have h' : AnalyticAt ℂ (logDeriv riemannZeta) (p t) := h.deriv.div h (hn t ht).2
    filter_upwards [(hp t).continuousAt.eventually h'.eventually_analyticAt] with u hu
    exact continuousAt_const.mul (hu.continuousAt.comp (hp u).continuousAt)
  · intro t ht
    obtain ⟨h1, h0⟩ := hn t ht
    convert (differentiableAt_riemannZeta h1).hasDerivAt.comp t (hp t) using 1
    · rfl
    · rw [logDeriv_apply]
      field_simp

private noncomputable def logH (u : ℝ) :=
  ∫ σ : ℝ in (-1 : ℝ)..2, logDeriv riemannZeta (σ + u * I)

private noncomputable def logV (a U : ℝ) :=
  ∫ t : ℝ in -U..U, logDeriv riemannZeta (a + t * I)

private lemma ofReal_deriv (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
  simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))

private lemma arg_horizontal {u : ℝ} (hu : 3000 ≤ |u|)
    (hne : ∀ w ∈ nontrivialZeros, w.im ≠ u) :
    |(logH u).im| ≤ (7 * (6 + 3 * Real.log |u|) + 1) * Real.pi := by
  have hl := Real.log_nonneg (by linarith : 1 ≤ |u|)
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) + u * I) 1 t :=
    (ofReal_deriv t).add_const _
  unfold logH
  rw [← one_mul (∫ σ : ℝ in (-1 : ℝ)..2, logDeriv riemannZeta (σ + u * I))]
  refine arg_zeta hp (by norm_num) (by positivity) ?_ (horizontal_count hu)
  intro σ hσ
  let z := (σ : ℂ) + u * I
  have hz : z.im = u := by simp [z]
  have hr : -3 / 2 ≤ z.re := by simp [z]; linarith [hσ.1]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · change z = 1 at h
    rw [h, one_im] at hz
    norm_num [← hz] at hu
  · exact hne z ⟨h, lt_of_not_ge (fun h' => zeta_ne_left hr h' h),
      lt_of_not_ge (fun h' => riemannZeta_ne_zero_of_one_le_re h' h)⟩ hz

private lemma arg_vertical_right {U : ℝ} (hU : 0 < U) : |(logV 2 U).re| ≤ Real.pi := by
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => 2 + (t : ℂ) * I) I t := by
    simpa using ((ofReal_deriv t).mul_const I).const_add 2
  have h := arg_zeta hp (neg_le_self hU.le) (le_refl (0 : ℝ)) (by
    intro t _
    refine ⟨?_, riemannZeta_ne_zero_of_one_le_re (by simp)⟩
    intro h
    have := congrArg Complex.re h
    norm_num at this) (by
    intro F hF
    have hf : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      have h' := real_zeta_pos (s := 2 + x * I) (by simp)
      linarith [(hF x hx).2])
    simp [hf])
  simpa [logV] using h

private lemma logV_cont {a : ℝ} (ha : a = -1 ∨ a = 2) :
    Continuous (fun t : ℝ => logDeriv riemannZeta (a + t * I)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let z := (a : ℂ) + t * I
  have hr : z.re = a := by simp [z]
  have hne : z ≠ 1 := fun h => by rw [h, one_re] at hr; rcases ha with h | h <;> linarith
  have hz : riemannZeta z ≠ 0 := by
    rcases ha with h | h
    · exact zeta_ne_left (by linarith) (by linarith)
    · exact riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hd := analyticOn_riemannZeta z hne
  exact (hd.deriv.div hd hz).continuousAt.comp (f := fun t : ℝ => (a : ℂ) + t * I) (by fun_prop)

private lemma real_part_left {t : ℝ} (ht : t ≠ 0) :
    -(logDeriv riemannZeta (-1 + t * I)).re ≤
      (logDeriv riemannZeta (2 + (-t : ℝ) * I)).re +
        (Real.log (2 + |t|) + 1 / 2 - Real.log (2 * Real.pi)) := by
  let s := (2 : ℂ) + (-t : ℝ) * I
  have hs : s.re = 2 := by simp [s]
  have hi : s.im = -t := by simp [s]
  have hn (n : ℤ) : s ≠ n := fun h => by rw [h, intCast_im] at hi; simp [ht] at hi
  have h := congrArg Complex.re (logDeriv_riemannZeta_one_sub hn
    (riemannZeta_ne_zero_of_one_le_re (by linarith)))
  rw [show 1 - s = -1 + (t : ℂ) * I by simp [s]; ring, add_re, sub_re, add_re, neg_re,
    ← ofReal_ofNat 2, ← ofReal_mul, ← ofReal_log (by positivity), ofReal_re] at h
  push_cast at h
  have ht0 : ((Real.pi : ℂ) / 2 * Complex.tan (Real.pi * s / 2)).re = 0 := by
    rw [mul_re, tan_two_re hs]; simp
  have hb := re_digamma_two hs
  rw [hi, abs_neg] at hb
  change _ ≤ (logDeriv riemannZeta s).re + _
  linarith

private lemma vertical_bound {U : ℝ} (hU : 0 < U) :
    (logV 2 U).re - (logV (-1) U).re ≤ 2 * Real.pi +
      2 * U * (Real.log (2 + U) + 1 / 2 - Real.log (2 * Real.pi)) := by
  let M := Real.log (2 + U) + 1 / 2 - Real.log (2 * Real.pi)
  let R := fun t : ℝ => logDeriv riemannZeta (((2 : ℝ) : ℂ) + t * I)
  let L := fun t : ℝ => logDeriv riemannZeta (((-1 : ℝ) : ℂ) + t * I)
  have hc : Continuous R := logV_cont (.inr rfl)
  have hd : Continuous L := logV_cont (.inl rfl)
  have hr : Continuous (fun t : ℝ => (R (-t)).re) := continuous_re.comp (hc.comp continuous_neg)
  have hl : Continuous (fun t : ℝ => (L t).re) := continuous_re.comp hd
  have hI : -(logV (-1) U).re ≤ (logV 2 U).re + 2 * U * M := by
    have h : (∫ t in -U..U, -(L t).re) ≤ ∫ t in -U..U, (R (-t)).re + M := by
      apply intervalIntegral.integral_mono_ae_restrict (neg_le_self hU.le)
        (hl.neg.intervalIntegrable ..) ((hr.add continuous_const).intervalIntegrable ..)
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        (ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]))] with t ht ht0
      have hle : |t| ≤ U := abs_le.mpr ht
      have hlog := Real.log_le_log (by positivity : 0 < 2 + |t|) (add_le_add_right hle 2)
      change -(L t).re ≤ (R (-t)).re + M
      have hb := real_part_left ht0
      simp only [L, R, M, ofReal_neg, ofReal_one, ofReal_ofNat] at hb ⊢
      linarith
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add (hr.intervalIntegrable ..)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_comp_neg (fun t => (R t).re), neg_neg,
      show U - -U = 2 * U by ring] at h
    unfold logV
    have ehr (f : ℝ → ℂ) (hf : Continuous f) : (∫ t in -U..U, (f t).re) =
        (∫ t in -U..U, f t).re := intervalIntegral.intervalIntegral_re (hf.intervalIntegrable ..)
    rw [ehr L hd, ehr R hc] at h
    exact h
  unfold M at hI
  linarith [(abs_le.mp (arg_vertical_right hU)).2]

end EdgeArguments

section ArgumentPrinciple

open Complex RectilinearRectangle Set Filter
open scoped Topology Interval

private lemma count_rectangle {U : ℝ} (hU : 0 < U)
    (ha : ∀ w ∈ nontrivialZeros, w.im ≠ -U) (hb : ∀ w ∈ nontrivialZeros, w.im ≠ U) :
    2 * Real.pi * ((∑ w ∈ window (-U) U, mult w) - 1) =
      (logH (-U)).im - (logH U).im + ((logV 2 U).re - (logV (-1) U).re) := by
  classical
  let S := (window (-U) U).map (Function.Embedding.subtype _)
  have hmem : ∀ w, w ∈ S ↔ w ∈ nontrivialZeros ∧ -U < w.im ∧ w.im < U := by
    intro w
    simp only [S, Finset.mem_map, window, Finite.mem_toFinset, mem_ofPred_eq,
      Function.Embedding.coe_subtype]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩, fun h => ⟨⟨w, h.1⟩, h.2, rfl⟩⟩
  have h1 : 1 ∉ S := fun h => (lt_irrefl 1) ((hmem _).mp h).1.2.2
  let c : ℂ → ℂ := fun z => if z = 1 then 1 else -(analyticOrderNatAt riemannZeta z : ℂ)
  let P := insert (1 : ℂ) S
  have hi : ∀ w ∈ P, Inside (ofBounds (-1) 2 (-U) U) w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | h
    · simp [Inside, hU]
    · obtain ⟨⟨_, h0, h1⟩, ha, hb⟩ := (hmem _).mp h
      simp only [Inside, ofBounds_first_re, ofBounds_first_im, ofBounds_second_re,
        ofBounds_second_im]
      exact ⟨by linarith, by linarith, ha, hb⟩
  have hd : ∀ z ∈ (ofBounds (-1) 2 (-U) U).carrier, z ∉ P →
      AnalyticAt ℂ (fun z => -logDeriv riemannZeta z) z := by
    intro z hz h
    simp only [carrier, Rectangle, mem_reProdIm, ofBounds_first_re, ofBounds_second_re,
      ofBounds_first_im, ofBounds_second_im, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2),
      uIcc_of_le (neg_le_self hU.le), mem_Icc] at hz
    simp only [P, Finset.mem_insert, not_or] at h
    have hz' := analyticOn_riemannZeta _ h.1
    refine (hz'.deriv.div hz' ?_).neg
    intro he
    have hw : z ∈ nontrivialZeros := ⟨he,
      lt_of_not_ge fun h => zeta_ne_left (by linarith [hz.1.1]) h he,
      lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h he⟩
    exact h.2 ((hmem z).mpr ⟨hw, lt_of_le_of_ne hz.2.1 (ha z hw).symm,
      lt_of_le_of_ne hz.2.2 (hb z hw)⟩)
  have hp : ∀ w ∈ P, SimplePart (fun z => -logDeriv riemannZeta z) w (c w) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | h
    · simpa [c] using neg_logDeriv_one_part
    · have hw' := ne_of_mem_of_not_mem h h1
      simpa [c, hw'] using neg_logDeriv_zero_part hw'
  have he := boundary_residues P c _ hi hd hp
  have hsum : ∑ w ∈ P, c w = 1 - ((∑ w ∈ window (-U) U, mult w : ℝ) : ℂ) := by
    rw [Finset.sum_insert h1, show c 1 = 1 by simp [c], sub_eq_add_neg, Finset.sum_map,
      Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    have hm : (w : ℂ) ∈ S := Finset.mem_map.mpr ⟨w, hw, rfl⟩
    simp [c, ne_of_mem_of_not_mem hm h1, mult]
  rw [hsum] at he
  have hl : -(logH (-U)) - -(logH U) + I * -(logV 2 U) - I * -(logV (-1) U) =
      (2 * Real.pi : ℂ) * I * (1 - ((∑ w ∈ window (-U) U, mult w : ℝ) : ℂ)) := by
    simpa only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im, ofBounds_second_re,
      ofBounds_second_im, intervalIntegral.integral_neg, smul_eq_mul, logH, logV] using he
  have him := congrArg Complex.im hl
  simp [mul_im, mul_re] at him
  linarith

private lemma count_numeric {T U : ℝ} (hT : 3000 ≤ T) (hUT : T ≤ U) (hu : U ≤ T + 1 / 4) :
    2 * ((7 * (6 + 3 * Real.log U) + 1) * Real.pi) + (2 * Real.pi +
      2 * U * (Real.log (2 + U) + 1 / 2 - Real.log (2 * Real.pi))) ≤
      2 * T * (Real.log T - 1) - 2 * Real.pi := by
  have hT0 : 0 < T := by linarith
  have hu0 : 0 < U := by linarith
  have hp := Real.pi_pos
  have hπ : 1.8 ≤ Real.log (2 * Real.pi) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h : Real.exp 2 ≤ 2.72 ^ 2 := by
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le
        (show Real.exp 1 ≤ 2.72 by linarith [Real.exp_one_lt_d9]) 2
      rw [← Real.exp_nat_mul] at h
      simpa using h
    have he : Real.exp 2 = Real.exp 1.8 * Real.exp 0.2 := by rw [← Real.exp_add]; norm_num
    have he' := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.2)
    norm_num at he
    nlinarith [Real.pi_gt_d2, Real.exp_pos 1.8]
  have h9 : Real.log 3000 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
      (show 2.7 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 9
    rw [← Real.exp_nat_mul] at h
    norm_num at h; linarith
  have hlog : Real.log U ≤ 8 + U / 3000 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < U / 3000 by positivity)
    rw [Real.log_div hu0.ne' (by norm_num)] at h
    linarith
  have hlu := Real.log_nonneg (by linarith : 1 ≤ U)
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (2 + U) / T by positivity)
  rw [Real.log_div (by positivity) hT0.ne', div_sub_one hT0.ne', le_div_iff₀ hT0] at h1
  have hlog' : Real.log (2 + U) ≤ 9 + U / 3000 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 + U) / 3000 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    linarith
  have h2 := mul_le_mul_of_nonneg_right (show U - T ≤ 1 / 4 by linarith)
    (Real.log_nonneg (by linarith : 1 ≤ 2 + U))
  have h3 := mul_le_mul_of_nonneg_left hπ hu0.le
  have h4 := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hlu
  linarith [Real.pi_lt_d2]

end ArgumentPrinciple

private lemma coarse_count (T : ℝ) (hT : 3000 ≤ T) (F : Finset nontrivialZeros)
    (hF : ∀ w ∈ F, ordinate w < T) : ∑ w ∈ F, mult w ≤ T / Real.pi * (Real.log T - 1) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨C, hC, h⟩ := exists_avoiding_height
  obtain ⟨U, ⟨hu, hv⟩, hg⟩ := h T (by rw [abs_of_pos hT0]; linarith)
  have hU : 0 < U := hT0.trans_le hu
  have hb : ∀ w ∈ nontrivialZeros, w.im ≠ U := by
    intro w hw he
    have h' := hg w hw
    rw [he, sub_self, abs_zero, abs_of_pos hT0] at h'
    have hl := Real.log_pos (by linarith : 1 < T)
    exact (show 0 < 1 / (C * Real.log T) by positivity).not_ge h'
  have ha : ∀ w ∈ nontrivialZeros, w.im ≠ -U := by
    intro w hw he
    exact hb _ (reflected_zero hw) (by simp [he])
  have hu' := hT.trans hu
  have hy := arg_horizontal (by rw [abs_of_pos hU]; exact hu' : 3000 ≤ |U|) hb
  have hz := arg_horizontal (by rw [abs_neg, abs_of_pos hU]; exact hu' : 3000 ≤ |-U|) ha
  rw [abs_neg, abs_of_pos hU] at hz
  rw [abs_of_pos hU] at hy
  have hsub : F ⊆ window (-U) U := by
    intro w hw
    rw [window, Set.Finite.mem_toFinset]
    exact abs_lt.mp (lt_of_lt_of_le (hF w hw) hu)
  have hsum : ∑ w ∈ F, mult w ≤ ∑ w ∈ window (-U) U, mult w :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
  refine hsum.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  linarith [count_rectangle hU ha hb, (abs_le.mp hz).2, (abs_le.mp hy).1,
    vertical_bound hU, count_numeric hT hu hv]

/-- **The zero-sum majorant.** Under the zero-free region, for `x ≥ exp(R · 8.36²)`,
`h = δ(x) x` and `y ∈ {x, x - 2h}`,
`∑_ρ m_ρ min(|ρ+1||ρ+2| h² (y+2h)^{Re ρ}, 4 (y+2h)^{Re ρ + 2}) / |ρ(ρ+1)(ρ+2)| ≤
h² x (δ(x) - x^{-1/4})`, the sum running over the zeros `ρ` of `ζ` in the open critical strip,
counted with multiplicity `m_ρ`. -/
private theorem tsum_zeroMajorant_le
    (hzfr : ∀ s : ℂ, 2 * Real.pi ≤ |s.im| →
      1 - 1 / (5.69693 * Real.log |s.im|) ≤ s.re → riemannZeta s ≠ 0)
    {x : ℝ} (hx : Real.exp (5.69693 * 8.36 ^ 2) ≤ x) {y : ℝ}
    (hy : y = x ∨ y = x - 2 * (delta x * x)) :
    ∑' ρ : nontrivialZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        min (‖((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)‖ * (delta x * x) ^ 2 *
            (y + 2 * (delta x * x)) ^ (ρ : ℂ).re)
          (4 * (y + 2 * (delta x * x)) ^ ((ρ : ℂ).re + 2)) /
        ‖(ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)‖ ≤
      (delta x * x) ^ 2 * x * (delta x - x ^ (-(1 / 4 : ℝ))) := by
  exact major_from_count coarse_count hzfr hx hy

private lemma norm_le_norm_add_one {ρ : ℂ} (h : 0 ≤ ρ.re) : ‖ρ‖ ≤ ‖ρ + 1‖ := by
  simpa using norm_le_norm_add_ofReal h zero_le_one

private lemma one_le_norm_add_two {ρ : ℂ} (h : 0 ≤ ρ.re) : 1 ≤ ‖ρ + 2‖ := by
  have h1 := Complex.abs_re_le_norm (ρ + 2)
  have h2 : (ρ + 2).re = ρ.re + 2 := by simp
  rw [h2, abs_of_nonneg (by linarith)] at h1
  linarith

private lemma norm_mul_mul_pos {ρ : ℂ} (h : 0 < ρ.re) :
    0 < ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ := by
  have hρ : ρ ≠ 0 := fun h' => by simp [h'] at h
  have hn0 : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  exact mul_pos (mul_pos hn0 (hn0.trans_le (norm_le_norm_add_one h.le)))
    (zero_lt_one.trans_le (one_le_norm_add_two h.le))

private lemma norm_sq_le_norm_mul_mul {ρ : ℂ} (h : 0 < ρ.re) :
    ‖ρ‖ ^ 2 ≤ ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ := by
  have h1 := norm_le_norm_add_one h.le
  have h2 := one_le_norm_add_two h.le
  have h3 : ‖ρ‖ * 1 ≤ ‖ρ + 1‖ * ‖ρ + 2‖ := mul_le_mul h1 h2 zero_le_one (norm_nonneg _)
  nlinarith [norm_nonneg ρ]

/-- The term of `zeroSum2` at a zero `ρ`. -/
private noncomputable def zeroTerm (y : ℝ) (ρ : ℂ) : ℂ :=
  (analyticOrderNatAt riemannZeta ρ : ℂ) * (y : ℂ) ^ (ρ + 2) / (ρ * (ρ + 1) * (ρ + 2))

private lemma rpow_re_add_two_le {y : ℝ} (hy : 1 ≤ y) {ρ : ℂ} (h1 : ρ.re < 1) :
    y ^ (ρ.re + 2) ≤ y ^ 3 := by
  calc y ^ (ρ.re + 2) ≤ y ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by linarith)
    _ = y ^ 3 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma norm_zeroTerm_le {y : ℝ} (hy : 1 ≤ y) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    ‖zeroTerm y ρ‖ ≤ y ^ 3 * ((analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2) := by
  have hρ : ρ ≠ 0 := fun h' => by simp [h'] at h0
  have hn0 : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hy0 : 0 < y := by linarith
  have hpow : ‖(y : ℂ) ^ (ρ + 2)‖ ≤ y ^ 3 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, show (ρ + 2).re = ρ.re + 2 by simp]
    exact rpow_re_add_two_le hy h1
  have hm : (0 : ℝ) ≤ analyticOrderNatAt riemannZeta ρ := Nat.cast_nonneg _
  rw [zeroTerm, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
    div_le_iff₀ (norm_mul_mul_pos h0)]
  have hsq := norm_sq_le_norm_mul_mul h0
  calc (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖(y : ℂ) ^ (ρ + 2)‖
      ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * y ^ 3 := by gcongr
    _ = y ^ 3 * ((analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2) * ‖ρ‖ ^ 2 := by
        field_simp
    _ ≤ _ := by gcongr

private lemma summable_zeroTerm {y : ℝ} (hy : 1 ≤ y) :
    Summable (fun ρ : nontrivialZeros => zeroTerm y ρ) :=
  Summable.of_norm_bounded (summable_mult_div_norm_sq.mul_left (y ^ 3))
    (fun ρ => norm_zeroTerm_le hy ρ.2.2.1 ρ.2.2.2)

section LimitShift

open Complex Filter Set MeasureTheory ArithmeticFunction
open scoped Topology Interval

private noncomputable def horizontal (x t : ℝ) : ℂ :=
  ∫ σ : ℝ in (-1 / 2 : ℝ)..2, perronIntegrand x (σ + t * I)

private lemma norm_horizontal {x t T D : ℝ} (hx : 1 ≤ x) (hT : 6 ≤ |T|)
    (ht : t ∈ Icc T (T + 1 / 4)) (hD : 0 < D)
    (hd : ∀ σ ∈ Icc (-1 / 2 : ℝ) 2, ‖logDeriv riemannZeta (σ + t * I)‖ ≤ D * (Real.log |T|) ^ 2) :
    ‖horizontal x t‖ ≤ 80 * D * x ^ 4 / |T| ^ 2 := by
  have hT0 : 0 < |T| := by linarith
  have hx0 : 0 < x := by linarith
  have ht' : |T| / 2 ≤ |t| := by
    have h := abs_sub_abs_le_abs_sub T t
    have hh : |T - t| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith
  have hl : Real.log |T| ^ 2 ≤ 4 * |T| := by
    have h : Real.log |T| ≤ 2 * Real.sqrt |T| := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hT0)
      rw [Real.log_sqrt hT0.le] at h
      linarith
    nlinarith [Real.sq_sqrt hT0.le, Real.log_nonneg (by linarith : 1 ≤ |T|)]
  unfold horizontal
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := D * (4 * |T|) * (x ^ 4 / ((|T| / 2) * (|T| / 2) * (|T| / 2)))) ?_).trans ?_
  · intro σ hσ
    rw [uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 2)] at hσ
    let z := (σ : ℂ) + t * I
    have hz : z.re = σ := by simp [z]
    have hzi : z.im = t := by simp [z]
    have hz0 := ht'.trans (show |t| ≤ ‖z‖ by rw [← hzi]; exact abs_im_le_norm _)
    have hz1 : |T| / 2 ≤ ‖z + 1‖ := ht'.trans (by simpa [hzi] using abs_im_le_norm (z + 1))
    have hz2 : |T| / 2 ≤ ‖z + 2‖ := ht'.trans (by simpa [hzi] using abs_im_le_norm (z + 2))
    have hp : x ^ (z + 2).re ≤ x ^ 4 := by
      have hr : (z + 2).re ≤ 4 := by norm_num [hz]; linarith [hσ.2]
      simpa using Real.rpow_le_rpow_of_exponent_le hx hr
    change ‖perronIntegrand x z‖ ≤ _
    rw [perronIntegrand, perronFactor, norm_mul, norm_neg, norm_div, norm_mul, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hx0]
    exact mul_le_mul ((hd _ ⟨hσ.1.le, hσ.2⟩).trans (mul_le_mul_of_nonneg_left hl hD.le))
      (by gcongr) (by positivity) (by positivity)
  · rw [show |(2 : ℝ) - (-1 / 2)| = 5 / 2 by norm_num]
    field_simp
    ring_nf
    norm_num

private lemma choose_heights {x : ℝ} (hx : 1 ≤ x) :
    ∃ u v : ℕ → ℝ, Tendsto u atTop atBot ∧ Tendsto v atTop atTop ∧
      Tendsto (fun k => horizontal x (u k)) atTop (𝓝 0) ∧
      Tendsto (fun k => horizontal x (v k)) atTop (𝓝 0) ∧
      ∀ k, u k < 0 ∧ 0 < v k ∧ (∀ w ∈ nontrivialZeros, w.im ≠ u k) ∧
          (∀ w ∈ nontrivialZeros, w.im ≠ v k) := by
  obtain ⟨D, hD, he⟩ := exists_logDeriv_height
  let T : ℕ → ℝ := fun k => k + 6
  have hT (k : ℕ) : 6 ≤ T k := by unfold T; simp
  have hT' (k : ℕ) : 0 ≤ T k := by linarith [hT k]
  have ht : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht0 : Tendsto (fun k => 80 * D * x ^ 4 / (T k) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ht.atTop_pow₀ (by norm_num))
  have hc (t : ℕ → ℝ) (h : ∀ k, |t k| = T k) :
      ∃ r : ℕ → ℝ, (∀ k, r k ∈ Icc (t k) (t k + 1 / 4)) ∧
        (∀ k, ∀ w ∈ nontrivialZeros, w.im ≠ r k) ∧
        Tendsto (fun k => horizontal x (r k)) atTop (𝓝 0) := by
    have ha : ∀ k, 6 ≤ |t k| := fun k => (h k).symm ▸ hT k
    choose r hr hr' hd using fun k => he (t k) (ha k)
    refine ⟨r, hr, hr', squeeze_zero_norm (fun k => ?_) ht0⟩
    simpa only [h k] using norm_horizontal hx (ha k) (hr k) hD (hd k)
  obtain ⟨u, hu, hu', hut⟩ := hc (fun k => -T k) (by intro k; simp [abs_of_nonneg (hT' k)])
  obtain ⟨v, hv, hv', hvt⟩ := hc T (fun k => abs_of_nonneg (hT' k))
  refine ⟨u, v, ?_, tendsto_atTop_mono (fun k => (hv k).1) ht, hut, hvt, fun k =>
    ⟨by linarith [(hu k).2, hT k], by linarith [(hv k).1, hT k], hu' k, hv' k⟩⟩
  exact tendsto_atBot_mono (fun k => (hu k).2)
    (tendsto_atBot_add_const_right _ _ (tendsto_neg_atTop_atBot.comp ht))

private lemma tendsto_window {u v : ℕ → ℝ} (hu : Tendsto u atTop atBot)
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun k => window (u k) (v k)) atTop atTop := by
  refine tendsto_atTop.2 fun F => ?_
  have h : ∀ w ∈ F, ∀ᶠ k in atTop, w ∈ window (u k) (v k) := by
    intro w _
    filter_upwards [hu.eventually_lt_atBot (w : ℂ).im,
      hv.eventually_gt_atTop (w : ℂ).im] with k h1 h2
    rw [window, Finite.mem_toFinset]
    exact ⟨h1, h2⟩
  exact (eventually_all_finset F).mpr h |>.mono fun _ h' => fun w hw => h' _ hw

private lemma contour_limit {x : ℝ} (hx : 1 ≤ x)
    (hs : Summable (fun w : nontrivialZeros => (analyticOrderNatAt riemannZeta (w : ℂ) : ℂ) *
      (x : ℂ) ^ ((w : ℂ) + 2) / ((w : ℂ) * ((w : ℂ) + 1) * ((w : ℂ) + 2)))) :
    ‖(x : ℂ) ^ 2 * mellinInv 2 (fun s => LSeries (fun n => (Λ n : ℂ)) s *
          (1 / (s * (s + 1) * (s + 2)))) x⁻¹ -
        ((x ^ 3 / 6 - Real.log (2 * Real.pi) * x ^ 2 / 2 : ℝ) : ℂ) + zeroSum2 x‖ ≤
      100 * x ^ (3 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨u, v, hu, hv, hu0, hv0, hgood⟩ := choose_heights hx
  have hr := intervalIntegral_tendsto_integral (right_integrable hx0) hu hv
  have hz := hs.hasSum.comp (tendsto_window hu hv)
  let M : ℂ := ((x ^ 3 / 6 - Real.log (2 * Real.pi) * x ^ 2 / 2 : ℝ) : ℂ)
  have ht := (((hu0.sub hv0).add (hr.const_mul I)).sub
    ((hz.const_sub M).const_mul (2 * Real.pi * I : ℂ))).norm
  have hl := le_of_tendsto ht (b := 2 * Real.pi * (100 * x ^ (3 / 2 : ℝ))) (by
    filter_upwards with k
    obtain ⟨huk, hvk, hu', hv'⟩ := hgood k
    have h := shift_rectangle hx0 huk hvk hu' hv'
    simp only [RectilinearRectangle.boundaryIntegral, RectilinearRectangle.ofBounds_first_re,
      RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_re,
      RectilinearRectangle.ofBounds_second_im, smul_eq_mul, Complex.ofReal_ofNat] at h
    simp only [horizontal, Function.comp_apply, M]
    rw [sub_eq_iff_eq_add.mp h, add_sub_cancel_left, norm_mul, norm_I, one_mul]
    exact left_integral_bound hx0 (huk.trans hvk).le)
  rw [sub_zero, zero_add, right_integral hx0] at hl
  unfold zeroSum2
  suffices h : 2 * Real.pi * ‖(x : ℂ) ^ 2 * mellinInv 2
      (fun s => LSeries (fun n => (Λ n : ℂ)) s * (1 / (s * (s + 1) * (s + 2)))) x⁻¹ - M +
        zeroSum2 x‖
      ≤ 2 * Real.pi * (100 * x ^ (3 / 2 : ℝ)) from le_of_mul_le_mul_left h (by positivity)
  conv_lhs => rw [show 2 * Real.pi = ‖(2 * Real.pi : ℂ) * I‖ by simp, ← norm_mul]
  convert hl using 2
  unfold zeroSum2
  ring

end LimitShift

/-- **Contour shift for the second Riesz mean.** For `x ≥ 2`, the integral
`x² (1/2π) ∫ x^{2+it} L(Λ, 2+it) / ((2+it)(3+it)(4+it)) dt` differs from
`x³/6 - (log 2π) x²/2 - ∑_ρ m_ρ x^{ρ+2}/(ρ(ρ+1)(ρ+2))` by at most `100 x^{3/2}`, the sum running
over the zeros `ρ` of `ζ` in the open critical strip, counted with multiplicity `m_ρ`. -/
private theorem norm_mellinInv_sub_le {x : ℝ} (hx : 2 ≤ x) :
    ‖(x : ℂ) ^ 2 * mellinInv 2 (fun s => LSeries (fun n => (Λ n : ℂ)) s *
          (1 / (s * (s + 1) * (s + 2)))) x⁻¹ -
        ((x ^ 3 / 6 - Real.log (2 * Real.pi) * x ^ 2 / 2 : ℝ) : ℂ) + zeroSum2 x‖ ≤
      100 * x ^ (3 / 2 : ℝ) := by
  exact contour_limit (by linarith) (summable_zeroTerm (by linarith))

/-- **Explicit formula for the second Riesz mean of `Λ`.** For `x ≥ 2`,
`|ψ₂(x) - x³/6 + (log 2π) x²/2 + ∑_ρ m_ρ x^{ρ+2}/(ρ(ρ+1)(ρ+2))| ≤ 100 x^{3/2}`. -/
private theorem norm_psi2_sub_le {x : ℝ} (hx : 2 ≤ x) :
    ‖((psi2 x - (x ^ 3 / 6 - Real.log (2 * Real.pi) * x ^ 2 / 2) : ℝ) : ℂ) + zeroSum2 x‖ ≤
      100 * x ^ (3 / 2 : ℝ) := by
  have h := norm_mellinInv_sub_le hx
  rw [← psi2_eq_mellinInv (by norm_num : (1 : ℝ) < 2) (by linarith)] at h
  convert h using 3
  push_cast
  ring

/-- **Second differences of the zero sum.** Under the zero-free region, for
`x ≥ exp(R · 8.36²)` with `0 < δ(x) ≤ 1/4`, `h = δ(x) x` and `y ∈ {x, x - 2h}`,
`|zeroSum2 (y + 2h) - 2 zeroSum2 (y + h) + zeroSum2 y| ≤ h² x (δ(x) - x^{-1/4})`. -/
private theorem norm_zeroSum2_secondDiff_le
    (hzfr : ∀ s : ℂ, 2 * Real.pi ≤ |s.im| →
      1 - 1 / (5.69693 * Real.log |s.im|) ≤ s.re → riemannZeta s ≠ 0)
    {x : ℝ} (hx : Real.exp (5.69693 * 8.36 ^ 2) ≤ x) (hδpos : 0 < delta x)
    (hδle : delta x ≤ 1 / 4) {y : ℝ} (hy : y = x ∨ y = x - 2 * (delta x * x)) :
    ‖zeroSum2 (y + 2 * (delta x * x)) - 2 * zeroSum2 (y + delta x * x) + zeroSum2 y‖ ≤
      (delta x * x) ^ 2 * x * (delta x - x ^ (-(1 / 4 : ℝ))) := by
  have hmaj := tsum_zeroMajorant_le hzfr hx hy
  have hx4 : 4 ≤ x := by
    have := Real.add_one_le_exp (5.69693 * 8.36 ^ 2)
    linarith
  set h := delta x * x with hh_def
  have hhpos : 0 < h := mul_pos hδpos (by linarith)
  have hhx : h ≤ x / 4 := by
    rw [hh_def]
    linarith [mul_le_mul_of_nonneg_right hδle (show (0 : ℝ) ≤ x by linarith)]
  have hy1 : 1 ≤ y := by rcases hy with rfl | rfl <;> linarith
  have hS1 := summable_zeroTerm (y := y + 2 * h) (by linarith)
  have hS2 := summable_zeroTerm (y := y + h) (by linarith)
  have hS3 := summable_zeroTerm hy1
  have H := ((hS1.hasSum.sub (hS2.hasSum.mul_left 2)).add hS3.hasSum)
  have e : zeroSum2 (y + 2 * h) - 2 * zeroSum2 (y + h) + zeroSum2 y =
      ∑' ρ : nontrivialZeros, (zeroTerm (y + 2 * h) ρ - 2 * zeroTerm (y + h) ρ +
        zeroTerm y ρ) := by
    rw [H.tsum_eq]
    rfl
  rw [e]
  set m : nontrivialZeros → ℝ := fun ρ => (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) with hm
  have hterm : ∀ ρ : nontrivialZeros,
      ‖zeroTerm (y + 2 * h) ρ - 2 * zeroTerm (y + h) ρ + zeroTerm y ρ‖ ≤
        m ρ * min (‖((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)‖ * h ^ 2 * (y + 2 * h) ^ (ρ : ℂ).re)
          (4 * (y + 2 * h) ^ ((ρ : ℂ).re + 2)) /
        ‖(ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)‖ := by
    intro ρ
    have h0 : 0 < (ρ : ℂ).re := ρ.2.2.1
    have hy0 : 0 < y := by linarith
    have heq : zeroTerm (y + 2 * h) ρ - 2 * zeroTerm (y + h) ρ + zeroTerm y ρ =
        (m ρ : ℂ) * (((y + 2 * h : ℝ) : ℂ) ^ ((ρ : ℂ) + 2) -
          2 * ((y + h : ℝ) : ℂ) ^ ((ρ : ℂ) + 2) + (y : ℂ) ^ ((ρ : ℂ) + 2)) /
          ((ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) := by
      simp only [zeroTerm, hm]
      push_cast
      ring
    rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    gcongr
    refine le_min (norm_cpow_secondDiff_le hy0 hhpos h0.le) ?_
    have hb := Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < y + 2 * h by linarith)
      ((ρ : ℂ) + 2)
    have hb2 := Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < y + h by linarith) ((ρ : ℂ) + 2)
    have hb3 := Complex.norm_cpow_eq_rpow_re_of_pos hy0 ((ρ : ℂ) + 2)
    have hre : ((ρ : ℂ) + 2).re = (ρ : ℂ).re + 2 := by simp
    rw [hre] at hb hb2 hb3
    have m2 : (y + h) ^ ((ρ : ℂ).re + 2) ≤ (y + 2 * h) ^ ((ρ : ℂ).re + 2) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have m3 : y ^ ((ρ : ℂ).re + 2) ≤ (y + 2 * h) ^ ((ρ : ℂ).re + 2) :=
      Real.rpow_le_rpow hy0.le (by linarith) (by linarith)
    calc _ ≤ ‖((y + 2 * h : ℝ) : ℂ) ^ ((ρ : ℂ) + 2) - 2 * ((y + h : ℝ) : ℂ) ^ ((ρ : ℂ) + 2)‖ +
          ‖(y : ℂ) ^ ((ρ : ℂ) + 2)‖ := norm_add_le _ _
      _ ≤ ‖((y + 2 * h : ℝ) : ℂ) ^ ((ρ : ℂ) + 2)‖ + ‖2 * ((y + h : ℝ) : ℂ) ^ ((ρ : ℂ) + 2)‖ +
          ‖(y : ℂ) ^ ((ρ : ℂ) + 2)‖ := by gcongr; exact norm_sub_le _ _
      _ = (y + 2 * h) ^ ((ρ : ℂ).re + 2) + 2 * (y + h) ^ ((ρ : ℂ).re + 2) +
          y ^ ((ρ : ℂ).re + 2) := by rw [norm_mul, hb, hb2, hb3]; norm_num
      _ ≤ _ := by linarith
  have hmajS : Summable (fun ρ : nontrivialZeros =>
      m ρ * min (‖((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)‖ * h ^ 2 * (y + 2 * h) ^ (ρ : ℂ).re)
          (4 * (y + 2 * h) ^ ((ρ : ℂ).re + 2)) /
        ‖(ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)‖) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
      (summable_mult_div_norm_sq.mul_left (4 * (y + 2 * h) ^ 3))
    · have h0 : 0 < (ρ : ℂ).re := ρ.2.2.1
      refine div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_min ?_ ?_)) (norm_nonneg _)
      · have : 0 ≤ (y + 2 * h) ^ (ρ : ℂ).re := Real.rpow_nonneg (by linarith) _
        positivity
      · have : 0 ≤ (y + 2 * h) ^ ((ρ : ℂ).re + 2) := Real.rpow_nonneg (by linarith) _
        positivity
    · have h0 : 0 < (ρ : ℂ).re := ρ.2.2.1
      have h1 : (ρ : ℂ).re < 1 := ρ.2.2.2
      have hpos := norm_mul_mul_pos h0
      have hsq := norm_sq_le_norm_mul_mul h0
      have hρ : (ρ : ℂ) ≠ 0 := fun h' => by simp [h'] at h0
      have hn0 : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ
      have hp3 := rpow_re_add_two_le (y := y + 2 * h) (by linarith) h1
      have hmin : min (‖((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)‖ * h ^ 2 * (y + 2 * h) ^ (ρ : ℂ).re)
          (4 * (y + 2 * h) ^ ((ρ : ℂ).re + 2)) ≤ 4 * (y + 2 * h) ^ 3 :=
        (min_le_right _ _).trans (by linarith)
      rw [show ‖(ρ : ℂ) * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)‖ =
          ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖ * ‖(ρ : ℂ) + 2‖ by rw [norm_mul, norm_mul],
        div_le_iff₀ hpos]
      have hm0 : (0 : ℝ) ≤ m ρ := Nat.cast_nonneg _
      calc m ρ * min _ _ ≤ m ρ * (4 * (y + 2 * h) ^ 3) := by gcongr
        _ = 4 * (y + 2 * h) ^ 3 * (m ρ / ‖(ρ : ℂ)‖ ^ 2) * ‖(ρ : ℂ)‖ ^ 2 := by field_simp
        _ ≤ _ := by
          have : 0 ≤ 4 * (y + 2 * h) ^ 3 * (m ρ / ‖(ρ : ℂ)‖ ^ 2) := by positivity
          exact mul_le_mul_of_nonneg_left hsq this
  have hnormS : Summable (fun ρ : nontrivialZeros =>
      ‖zeroTerm (y + 2 * h) ρ - 2 * zeroTerm (y + h) ρ + zeroTerm y ρ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmajS
  exact (norm_tsum_le_tsum_norm hnormS).trans
    ((hnormS.tsum_le_tsum hterm hmajS).trans hmaj)

/-- The main term `y³/6 - (log 2π) y²/2` of the explicit formula for `ψ₂`. -/
private noncomputable def mainTerm (y : ℝ) : ℝ :=
  y ^ 3 / 6 - Real.log (2 * Real.pi) * y ^ 2 / 2

/-- The remainder of the explicit formula for `ψ₂`. -/
private noncomputable def errTerm (y : ℝ) : ℝ :=
  (((psi2 y - mainTerm y : ℝ) : ℂ) + zeroSum2 y).re

private lemma psi2_eq (y : ℝ) : psi2 y = mainTerm y + errTerm y - (zeroSum2 y).re := by
  simp only [errTerm, Complex.add_re, Complex.ofReal_re]
  ring

private lemma abs_errTerm_le {y : ℝ} (hy : 2 ≤ y) : |errTerm y| ≤ 100 * y ^ 2 := by
  unfold errTerm mainTerm
  refine (Complex.abs_re_le_norm _).trans ((norm_psi2_sub_le hy).trans ?_)
  have h1 : y ^ (3 / 2 : ℝ) ≤ y ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_two] at h1
  linarith

private lemma abs_secondDiff_sub_le {y h c : ℝ} (hy : 2 ≤ y) (hh : 0 < h) (hc : y + 2 * h ≤ c) :
    |(psi2 (y + 2 * h) - 2 * psi2 (y + h) + psi2 y) -
        (h ^ 2 * (y + h) - Real.log (2 * Real.pi) * h ^ 2) +
        (zeroSum2 (y + 2 * h) - 2 * zeroSum2 (y + h) + zeroSum2 y).re| ≤ 400 * c ^ 2 := by
  have e1 := abs_errTerm_le (y := y + 2 * h) (by linarith)
  have e2 := abs_errTerm_le (y := y + h) (by linarith)
  have e3 := abs_errTerm_le hy
  have hre : (zeroSum2 (y + 2 * h) - 2 * zeroSum2 (y + h) + zeroSum2 y).re =
      (zeroSum2 (y + 2 * h)).re - 2 * (zeroSum2 (y + h)).re + (zeroSum2 y).re := by
    simp
  have key : (psi2 (y + 2 * h) - 2 * psi2 (y + h) + psi2 y) -
      (h ^ 2 * (y + h) - Real.log (2 * Real.pi) * h ^ 2) +
      (zeroSum2 (y + 2 * h) - 2 * zeroSum2 (y + h) + zeroSum2 y).re =
      errTerm (y + 2 * h) - 2 * errTerm (y + h) + errTerm y := by
    rw [hre, psi2_eq (y + 2 * h), psi2_eq (y + h), psi2_eq y]
    simp only [mainTerm]
    ring
  rw [key]
  have s1 : (y + 2 * h) ^ 2 ≤ c ^ 2 := by nlinarith
  have s2 : (y + h) ^ 2 ≤ c ^ 2 := by nlinarith
  have s3 : y ^ 2 ≤ c ^ 2 := by nlinarith
  rw [abs_le] at e1 e2 e3 ⊢
  constructor <;> linarith

private lemma numeric_margin {L X : ℝ} (hL : 398 ≤ L) (hX : 0 ≤ X) (hXL : X ≤ L / 40) :
    Real.log (2 * Real.pi) + 1600 * Real.exp (2 * X) + 1.387 * Real.exp (L * (1 / 2)) +
      26 * Real.exp (L * (1 / 3)) < Real.exp (3 * L / 4) := by
  have hpi : Real.log (2 * Real.pi) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * Real.pi by positivity)
    have := Real.pi_le_four
    linarith
  have hE := Real.exp_pos (3 * L / 4)
  have ha : 56 ≤ Real.exp (3 * L / 4) := by
    have := Real.add_one_le_exp (3 * L / 4)
    linarith
  have hb : 1600 * Real.exp (2 * X) ≤ Real.exp (3 * L / 4) / 8 := by
    have hsplit : Real.exp (3 * L / 4) = Real.exp (2 * X) * Real.exp (3 * L / 4 - 2 * X) := by
      rw [← Real.exp_add]
      ring_nf
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 3 * L / 4 - 2 * X by linarith)
    have hQ : 12800 ≤ Real.exp (3 * L / 4 - 2 * X) := by nlinarith
    rw [hsplit]
    nlinarith [Real.exp_pos (2 * X)]
  have hc : 1.387 * Real.exp (L * (1 / 2)) ≤ Real.exp (3 * L / 4) / 8 := by
    have hsplit : Real.exp (3 * L / 4) = Real.exp (L * (1 / 2)) * Real.exp (L / 4) := by
      rw [← Real.exp_add]
      ring_nf
    have hq := Real.add_one_le_exp (L / 4)
    rw [hsplit]
    nlinarith [Real.exp_pos (L * (1 / 2))]
  have hd : 26 * Real.exp (L * (1 / 3)) ≤ Real.exp (3 * L / 4) / 8 := by
    have hsplit : Real.exp (3 * L / 4) = Real.exp (L * (1 / 3)) * Real.exp (5 * L / 12) := by
      rw [← Real.exp_add]
      ring_nf
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 5 * L / 12 by linarith)
    have hQ : 208 ≤ Real.exp (5 * L / 12) := by nlinarith
    rw [hsplit]
    nlinarith [Real.exp_pos (L * (1 / 3))]
  linarith

private lemma abs_psi_sub_le_aux
    (hzfr : ∀ s : ℂ, 2 * Real.pi ≤ |s.im| →
      1 - 1 / (5.69693 * Real.log |s.im|) ≤ s.re → riemannZeta s ≠ 0)
    {x : ℝ} (hx : Real.exp (5.69693 * 8.36 ^ 2) ≤ x) (hx4 : 4 ≤ x)
    (hδpos : 0 < delta x) (hδle : delta x ≤ 1 / 4) :
    |Chebyshev.psi x - x| ≤ 2 * (delta x * x) - x * x ^ (-(1 / 4 : ℝ)) +
      Real.log (2 * Real.pi) + 1600 / delta x ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hZup := norm_zeroSum2_secondDiff_le hzfr hx hδpos hδle (y := x) (Or.inl rfl)
  have hZlo := norm_zeroSum2_secondDiff_le hzfr hx hδpos hδle (y := x - 2 * (delta x * x))
    (Or.inr rfl)
  set δ := delta x with hδ_def
  set h := δ * x with hh_def
  set q := x ^ (-(1 / 4 : ℝ)) with hq_def
  have hhpos : 0 < h := mul_pos hδpos hxpos
  have hhx : h ≤ x / 4 := by
    rw [hh_def]
    linarith [mul_le_mul_of_nonneg_right hδle hxpos.le]
  have hup := (psi2_secondDiff_mem hxpos.le hhpos).1
  have hEup := abs_secondDiff_sub_le (y := x) (c := 2 * x) (by linarith) hhpos (by linarith)
  have hlo := (psi2_secondDiff_mem (x := x - 2 * h) (by linarith) hhpos).2
  have hElo := abs_secondDiff_sub_le (y := x - 2 * h) (c := 2 * x) (by linarith) hhpos
    (by linarith)
  rw [show x - 2 * h + 2 * h = x by ring] at hlo hElo hZlo
  have hreu := (Complex.abs_re_le_norm _).trans hZup
  have hrel := (Complex.abs_re_le_norm _).trans hZlo
  rw [abs_le] at hreu hrel hEup hElo
  have hh2 : 0 < h ^ 2 := by positivity
  have e1 : h ^ 2 * (Chebyshev.psi x - x) = h ^ 2 * Chebyshev.psi x - h ^ 2 * x := by ring
  have e2 : h ^ 2 * (x + h) = h ^ 2 * x + h ^ 3 := by ring
  have e3 : (2 * x) ^ 2 = 4 * x ^ 2 := by ring
  have e5 : h ^ 2 * (x - 2 * h + h) = h ^ 2 * x - h ^ 3 := by ring
  have hxq : h ^ 2 * x * (δ - q) = h ^ 3 - h ^ 2 * x * q := by rw [hh_def]; ring
  have hW : h ^ 2 * (2 * h - x * q + Real.log (2 * Real.pi) + 1600 / δ ^ 2) =
      2 * h ^ 3 - h ^ 2 * x * q + Real.log (2 * Real.pi) * h ^ 2 + 1600 * x ^ 2 := by
    rw [hh_def]
    field_simp
  have e4 : h ^ 2 * -(2 * h - x * q + Real.log (2 * Real.pi) + 1600 / δ ^ 2) =
      -(h ^ 2 * (2 * h - x * q + Real.log (2 * Real.pi) + 1600 / δ ^ 2)) := by ring
  have hlog : 0 ≤ Real.log (2 * Real.pi) * h ^ 2 :=
    mul_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) hh2.le
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ hh2
    linarith
  · refine le_of_mul_le_mul_left ?_ hh2
    linarith

/-- **Dusart's bound for `ψ`, with room for `ψ - ϑ`.** Under the zero-free region, for
`x ≥ exp(R max(8.36, 8/R)²)`,
`|ψ(x) - x| + 1.387 √x + 26 x^{1/3} < x √(8/π) X^{1/2} e^{-X}`. -/
private theorem abs_psi_sub_add_lt
    (hzfr : ∀ s : ℂ, 2 * Real.pi ≤ |s.im| →
      1 - 1 / (5.69693 * Real.log |s.im|) ≤ s.re → riemannZeta s ≠ 0)
    {x : ℝ} (hx : Real.exp (5.69693 * (max 8.36 (8 / 5.69693)) ^ 2) ≤ x) :
    |Chebyshev.psi x - x| + (1.387 * Real.sqrt x + 26 * x ^ (1 / 3 : ℝ)) <
      x * Real.sqrt (8 / Real.pi)
        * Real.sqrt (Real.sqrt (Real.log x / 5.69693))
        * Real.exp (-(Real.sqrt (Real.log x / 5.69693))) := by
  have hmax : max (8.36 : ℝ) (8 / 5.69693) = 8.36 := max_eq_left (by norm_num)
  rw [hmax] at hx
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx
  have hx4 : 4 ≤ x := by
    have := Real.add_one_le_exp (5.69693 * 8.36 ^ 2)
    linarith
  have hL : 5.69693 * 8.36 ^ 2 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  have hXsq : Real.sqrt (Real.log x / 5.69693) ^ 2 = Real.log x / 5.69693 :=
    Real.sq_sqrt (div_nonneg (by linarith) (by norm_num))
  have hX : 8.36 ≤ Real.sqrt (Real.log x / 5.69693) :=
    Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hδX : delta x = Real.sqrt (2 * Real.sqrt (Real.log x / 5.69693) / Real.pi) *
      Real.exp (-Real.sqrt (Real.log x / 5.69693)) := rfl
  have hrhs : x * Real.sqrt (8 / Real.pi) * Real.sqrt (Real.sqrt (Real.log x / 5.69693)) *
      Real.exp (-Real.sqrt (Real.log x / 5.69693)) = 2 * (delta x * x) := by
    have : Real.sqrt (8 / Real.pi) * Real.sqrt (Real.sqrt (Real.log x / 5.69693)) =
        2 * Real.sqrt (2 * Real.sqrt (Real.log x / 5.69693) / Real.pi) := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [show 8 / Real.pi * Real.sqrt (Real.log x / 5.69693) =
          2 ^ 2 * (2 * Real.sqrt (Real.log x / 5.69693) / Real.pi) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hδX, mul_assoc x, this]
    ring
  rw [hrhs]
  generalize hXdef : Real.sqrt (Real.log x / 5.69693) = X at hXsq hX hδX
  generalize hLdef : Real.log x = L at hL hXsq
  have hLX : L = 5.69693 * X ^ 2 := by rw [hXsq]; field_simp
  have hXL : X ≤ L / 40 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X) (by linarith : (0 : ℝ) ≤ X - 8.36)]
  have hsq1 : 1 ≤ Real.sqrt (2 * X / Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have hsqX : Real.sqrt (2 * X / Real.pi) ≤ X := by
    rw [Real.sqrt_le_left (by linarith), div_le_iff₀ Real.pi_pos]
    nlinarith [Real.two_le_pi]
  have hexpX : 4 * X ≤ Real.exp X := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ X by linarith)
    nlinarith
  have hδpos : 0 < delta x := by rw [hδX]; positivity
  have hδlow : Real.exp (-X) ≤ delta x := by
    rw [hδX]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hsq1
  have hδle : delta x ≤ 1 / 4 := by
    rw [hδX, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos X)]
    linarith
  have haux := abs_psi_sub_le_aux hzfr hx hx4 hδpos hδle
  have hxq : x * x ^ (-(1 / 4 : ℝ)) = Real.exp (3 * L / 4) := by
    rw [Real.rpow_def_of_pos hxpos, hLdef]
    conv_lhs => rw [← Real.exp_log hxpos, hLdef]
    rw [← Real.exp_add]
    ring_nf
  have hsqrt : Real.sqrt x = Real.exp (L * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxpos, hLdef]
  have hcbrt : x ^ (1 / 3 : ℝ) = Real.exp (L * (1 / 3)) := by
    rw [Real.rpow_def_of_pos hxpos, hLdef]
  have hinv : 1600 / delta x ^ 2 ≤ 1600 * Real.exp (2 * X) := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : Real.exp (2 * X) * Real.exp (-X) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    calc (1600 : ℝ) = 1600 * Real.exp (2 * X) * Real.exp (-X) ^ 2 := by
          rw [mul_assoc, h2, mul_one]
      _ ≤ 1600 * Real.exp (2 * X) * delta x ^ 2 := by gcongr
  have hnum := numeric_margin (L := L) (X := X) (by linarith) (by linarith) hXL
  rw [hsqrt, hcbrt]
  rw [hxq] at haux
  linarith

end Dusart2016Tail

/-- **Dusart's bound for $\vartheta$ and $\psi$ from a zero-free region.** Let $R = 5.69693$, let
$\log$ be the natural logarithm, and let $\vartheta(x) = \sum_{p \le x} \log p$ (over primes $p$)
and $\psi(x) = \sum_{n \le x} \Lambda(n)$, with $\Lambda$ the von Mangoldt function, be
Chebyshev's functions. Suppose the Riemann zeta function has no zero $s$ with
$|\operatorname{Im} s| \ge 2\pi$ and
$\operatorname{Re} s \ge 1 - \frac{1}{R \log |\operatorname{Im} s|}$. Then for every real
number $x \ge \exp\bigl(R \max(8.36, 8/R)^2\bigr)$, writing $X = \sqrt{(\log x)/R}$,
$$\max\bigl(|\vartheta(x) - x|, |\psi(x) - x|\bigr) < x \sqrt{8/\pi}\, X^{1/2} e^{-X}.$$

Source: Pierre Dusart, *Estimates of ψ, θ for large values of x without the Riemann
hypothesis*, Math. Comp. 85 (2016), 875–888, Theorem 1.1. -/
public theorem dusart2016_tail_theorem
    (hzfr : ∀ s : ℂ, 2 * Real.pi ≤ |s.im| →
      1 - 1 / (5.69693 * Real.log |s.im|) ≤ s.re → riemannZeta s ≠ 0)
    (x : ℝ) (hx : Real.exp (5.69693 * (max 8.36 (8 / 5.69693)) ^ 2) ≤ x) :
    max |Chebyshev.theta x - x| |Chebyshev.psi x - x|
      < x * Real.sqrt (8 / Real.pi)
        * Real.sqrt (Real.sqrt (Real.log x / 5.69693))
        * Real.exp (-(Real.sqrt (Real.log x / 5.69693))) := by
  have hmain := Dusart2016Tail.abs_psi_sub_add_lt hzfr hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le.trans hx
  have hgap := Chebyshev.psi_sub_theta_le_sqrt_add_cbrt hx0
  have hle := Chebyshev.theta_le_psi x
  have hmargin : 0 ≤ 1.387 * Real.sqrt x + 26 * x ^ (1 / 3 : ℝ) := by positivity
  refine max_lt ?_ (by linarith)
  have htheta : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
    rw [abs_le]
    constructor <;> cases abs_cases (Chebyshev.psi x - x) <;> linarith
  linarith

end MetaMathlibExt
