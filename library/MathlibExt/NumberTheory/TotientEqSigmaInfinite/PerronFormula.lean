/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.PerronKernel
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Perron formula for character sums

`perron_psiChar` bounds the truncation error for the von Mangoldt sum twisted by a Dirichlet
character when `2 ≤ x` and `2 ≤ T ≤ 2 x`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

/-- `∑_{n ≥ 1} Λ(n) χ(n) n^{-s}`, equal to `-L'(s, χ) / L(s, χ)` for nonzero modulus
and `re s > 1`. -/
noncomputable def vonMangoldtChar {r : ℕ} (χ : DirichletCharacter ℂ r) (s : ℂ) : ℂ :=
  LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) s

/-- The truncated Perron integral `(1 / 2πi) ∫_{c - iT}^{c + iT} F(s) (x ^ s - 1) / s ds` with
`c = 1 + 1 / log x` and `F = vonMangoldtChar χ`. -/
noncomputable def perronIntegral {r : ℕ} (χ : DirichletCharacter ℂ r) (x T : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ in (-T)..T,
    vonMangoldtChar χ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I) *
      (((x : ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I) - 1) /
        (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I))

/-- The truncated Perron integral as a sum over `n`: for `x ≥ 2`, real `T` and
`c = 1 + 1 / log x`, with
`K(y) = perronKernel y c T = (1 / 2π) ∫_{-T}^{T} y ^ (c + it) / (c + it) dt`,
`ψ(x, χ) - perronIntegral χ x T = ∑ₙ Λ(n) χ(n) ([n ≤ x] - K(x / n) + K(1 / n))`. -/
private theorem psiChar_sub_perronIntegral {r : ℕ} (χ : DirichletCharacter ℂ r) {x : ℝ} (T : ℝ)
    (hx : 2 ≤ x) :
    ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
        perronIntegral χ x T =
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n *
        ((if (n : ℝ) ≤ x then 1 else 0) -
          PerronKernel.perronKernel (x / n) (1 + 1 / Real.log x) T +
          PerronKernel.perronKernel (1 / n) (1 + 1 / Real.log x) T) := by
  set c : ℝ := 1 + 1 / Real.log x with hc
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hc1 : 1 < c := by rw [hc]; have := one_div_pos.mpr hlx; linarith
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := by linarith
  set s : ℝ → ℂ := fun t => (c : ℂ) + t * Complex.I with hs
  have hs0 : ∀ t, s t ≠ 0 := fun t h => by
    have := congrArg Complex.re h; simp [hs] at this; linarith
  have hcs : Continuous s := by rw [hs]; fun_prop
  have hsnorm : ∀ t, c ≤ ‖s t‖ := fun t => by
    have h1 : (s t).re = c := by simp [hs]
    calc c = |(s t).re| := by rw [h1, abs_of_pos hc0]
      _ ≤ ‖s t‖ := Complex.abs_re_le_norm _
  set f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n with hf
  let g : ℕ → C(ℝ, ℂ) := fun n => ⟨fun t => (1 / (2 * Real.pi)) * (f n *
      (((x / n : ℝ) : ℂ) ^ s t / s t - ((1 / n : ℝ) : ℂ) ^ s t / s t)), by
    refine continuous_const.mul (continuous_const.mul ?_)
    exact ((hcs.const_cpow (Or.inr hs0)).div hcs hs0).sub
      ((hcs.const_cpow (Or.inr hs0)).div hcs hs0)⟩
  have hg : ∀ n t, g n t = (1 / (2 * Real.pi)) * (f n *
      (((x / n : ℝ) : ℂ) ^ s t / s t - ((1 / n : ℝ) : ℂ) ^ s t / s t)) := fun _ _ => rfl
  -- pointwise sum
  have hpt : ∀ t, ∑' n, g n t = (1 / (2 * Real.pi)) *
      (vonMangoldtChar χ (s t) * (((x : ℂ) ^ s t - 1) / s t)) := by
    intro t
    have hterm : ∀ n, g n t = (1 / (2 * Real.pi)) *
        (LSeries.term f (s t) n * (((x : ℂ) ^ s t - 1) / s t)) := by
      intro n
      rw [hg]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hf, LSeries.term_zero]
      · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        have hns : (n : ℂ) ^ s t ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)
        rw [LSeries.term_of_ne_zero hn.ne']
        have e1 : ((x / n : ℝ) : ℂ) ^ s t = (x : ℂ) ^ s t / (n : ℂ) ^ s t := by
          rw [Complex.ofReal_div, Complex.ofReal_natCast,
            ← Complex.ofReal_natCast, Complex.div_cpow_ofReal_nonneg hx0.le (Nat.cast_nonneg n)]
        have e2 : ((1 / n : ℝ) : ℂ) ^ s t = 1 / (n : ℂ) ^ s t := by
          rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
            ← Complex.ofReal_natCast, ← Complex.ofReal_one,
            Complex.div_cpow_ofReal_nonneg zero_le_one (Nat.cast_nonneg n), Complex.ofReal_one,
            Complex.one_cpow]
        rw [e1, e2]
        field_simp
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_mul_right]
    rfl
  -- a summable bound for the integrands
  set b : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n * (x ^ c + 1) * (1 / (n : ℝ)) ^ c
    with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    simp only [hb]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (Real.rpow_nonneg (by positivity) _)
  have hbsum : Summable b := by
    have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt
      (s := (c : ℂ)) (by simpa using hc1)).norm
    refine (h.mul_left (x ^ c + 1)).congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hb]
    · rw [LSeries.term_of_ne_zero hn.ne', norm_div, Complex.norm_natCast_cpow_of_pos hn,
        Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.ofReal_re]
      simp only [hb]
      rw [Real.div_rpow zero_le_one (Nat.cast_nonneg n), Real.one_rpow]
      ring
  have hgb : ∀ n t, ‖g n t‖ ≤ b n := by
    intro n t
    rw [hg]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hf, hb]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hst := hsnorm t
    have hsp : 0 < ‖s t‖ := by linarith
    have hre : (s t).re = c := by simp [hs]
    have hA : ‖((x / n : ℝ) : ℂ) ^ s t‖ = (x / n) ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
    have hB : ‖((1 / n : ℝ) : ℂ) ^ s t‖ = (1 / n) ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
    have hfn : ‖f n‖ ≤ ArithmeticFunction.vonMangoldt n := by
      rw [hf, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc ArithmeticFunction.vonMangoldt n * ‖χ n‖ ≤ ArithmeticFunction.vonMangoldt n * 1 :=
            mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ n)
              ArithmeticFunction.vonMangoldt_nonneg
        _ = _ := mul_one _
    have hdiff : ‖((x / n : ℝ) : ℂ) ^ s t / s t - ((1 / n : ℝ) : ℂ) ^ s t / s t‖ ≤
        ((x / n) ^ c + (1 / n) ^ c) / c := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, hA, hB, ← add_div]
      exact div_le_div_of_nonneg_left (by positivity) hc0 hst
    have hxn : (x / n) ^ c = x ^ c * (1 / n) ^ c := by
      rw [div_eq_mul_one_div x, Real.mul_rpow hx0.le (by positivity)]
    have hpi : 1 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
    have hnorm2 : ‖(1 / (2 * (Real.pi : ℂ)) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    have hcc : ((x / n) ^ c + (1 / n) ^ c) / c ≤ (x / n) ^ c + (1 / n) ^ c :=
      div_le_self (by positivity) hc1.le
    rw [norm_mul, norm_mul, hnorm2]
    calc 1 / (2 * Real.pi) * (‖f n‖ *
          ‖((x / n : ℝ) : ℂ) ^ s t / s t - ((1 / n : ℝ) : ℂ) ^ s t / s t‖)
        ≤ 1 * (ArithmeticFunction.vonMangoldt n * ((x / n) ^ c + (1 / n) ^ c)) := by
          gcongr
          exact hdiff.trans hcc
      _ = b n := by simp only [hb]; rw [hxn]; ring
  have hres : Summable fun n => ‖(g n).restrict
      (⟨Set.uIcc (-T) T, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ :=
    hbsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
      (ContinuousMap.norm_le _ (hb0 n)).mpr fun t => hgb n t
  have hint := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hres
  have hPI : perronIntegral χ x T = ∫ t in (-T)..T, ∑' n, g n t := by
    rw [intervalIntegral.integral_congr (g := fun t => (1 / (2 * Real.pi)) *
      (vonMangoldtChar χ (s t) * (((x : ℂ) ^ s t - 1) / s t))) (fun t _ => hpt t),
      intervalIntegral.integral_const_mul]
    rfl
  have hcont : ∀ y : ℝ, Continuous fun t => (y : ℂ) ^ s t / s t := fun y =>
    (hcs.const_cpow (Or.inr hs0)).div hcs hs0
  have hgint : ∀ n, ∫ t in (-T)..T, g n t = f n *
      (PerronKernel.perronKernel (x / n) c T - PerronKernel.perronKernel (1 / n) c T) := by
    intro n
    simp only [hg]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hcont _).intervalIntegrable _ _)
        ((hcont _).intervalIntegrable _ _)]
    simp only [PerronKernel.perronKernel]
    ring
  have hψ : ∑ n ∈ Finset.range (⌊x⌋₊ + 1), f n =
      ∑' n : ℕ, f n * (if (n : ℝ) ≤ x then 1 else 0) := by
    rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊ + 1))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have : (n : ℝ) ≤ x := by
        have h1 : n ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        exact (Nat.le_floor_iff hx0.le).mp h1
      simp [this]
    · intro n hn
      have : ¬ (n : ℝ) ≤ x := by
        intro h
        exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hx0.le).mpr h)))
      simp [this]
  have hsa : Summable fun n : ℕ => f n * (if (n : ℝ) ≤ x then 1 else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.range (⌊x⌋₊ + 1))
    intro n hn
    have : ¬ (n : ℝ) ≤ x := by
      intro h
      exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hx0.le).mpr h)))
    simp [this]
  have hsb : Summable fun n => ∫ t in (-T)..T, g n t := hint.summable
  rw [hψ, hPI, ← hint.tsum_eq, ← hsa.tsum_sub hsb]
  refine tsum_congr fun n => ?_
  rw [hgint n]
  ring

namespace Internal

/-- `∫_{-T}^{T} (1 + |t|)⁻¹ dt = 2 log (1 + T)` for `T ≥ 0`. -/
theorem integral_inv_one_add_abs {T : ℝ} (hT : 0 ≤ T) :
    ∫ t : ℝ in (-T)..T, (1 + |t|)⁻¹ = 2 * Real.log (1 + T) := by
  have h1 : ∫ t : ℝ in (0 : ℝ)..T, (1 + |t|)⁻¹ = Real.log (1 + T) := by
    rw [intervalIntegral.integral_congr (g := fun t => (1 + t)⁻¹) (fun t ht => by
      rw [Set.uIcc_of_le hT] at ht; simp only [abs_of_nonneg ht.1])]
    rw [intervalIntegral.integral_comp_add_left (fun x => x⁻¹) 1, add_zero,
      integral_inv_of_pos one_pos (by linarith), div_one]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (1 + |t|)⁻¹) MeasureTheory.volume a b :=
    fun a b => (Continuous.inv₀ (by fun_prop) fun t => by positivity).intervalIntegrable a b
  have h2 : ∫ t : ℝ in (-T)..0, (1 + |t|)⁻¹ = Real.log (1 + T) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := T) (fun t : ℝ => (1 + |t|)⁻¹)
    simp only [abs_neg, neg_zero] at this
    rw [← this, h1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 _), h1, h2]; ring

end Internal

open Internal (integral_inv_one_add_abs)

/-- Trivial bound for the truncated Perron kernel: for `y > 0`, `c ≥ 1` and `T ≥ 2`,
`‖K(y, c, T)‖ ≤ y ^ c (1 + log T)`. -/
private theorem norm_perronKernel_le {y c T : ℝ} (hy : 0 < y) (hc : 1 ≤ c) (hT : 2 ≤ T) :
    ‖PerronKernel.perronKernel y c T‖ ≤ y ^ c * (1 + Real.log T) := by
  have hT0 : 0 < T := by linarith
  have hc0 : 0 < c := by linarith
  set g : ℝ → ℝ := fun t => 1 / (1 + |t|) with hgdef
  have hgc : Continuous g := by
    rw [hgdef]
    exact continuous_const.div (continuous_const.add continuous_abs)
      (fun t => by positivity)
  have hpt : ∀ t : ℝ, ‖(y : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I)‖ ≤
      y ^ c * (2 * g t) := by
    intro t
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hre : ((c : ℂ) + t * Complex.I).re = c := by simp
    rw [hre]
    have hn : (1 + |t|) / 2 ≤ ‖(c : ℂ) + t * Complex.I‖ := by
      have h1 : |c| ≤ ‖(c : ℂ) + t * Complex.I‖ := by
        have := Complex.abs_re_le_norm ((c : ℂ) + t * Complex.I); simpa using this
      have h2 : |t| ≤ ‖(c : ℂ) + t * Complex.I‖ := by
        have := Complex.abs_im_le_norm ((c : ℂ) + t * Complex.I); simpa using this
      rw [abs_of_pos hc0] at h1
      linarith
    have hpos : 0 < (1 + |t|) / 2 := by positivity
    rw [hgdef]
    calc y ^ c / ‖(c : ℂ) + t * Complex.I‖ ≤ y ^ c / ((1 + |t|) / 2) :=
          div_le_div_of_nonneg_left (by positivity) hpos hn
      _ = y ^ c * (2 * (1 / (1 + |t|))) := by field_simp
  have hint : ∫ t in (-T)..T, g t = 2 * Real.log (1 + T) := by
    simpa only [hgdef, one_div] using integral_inv_one_add_abs hT0.le
  have hcont : Continuous fun t : ℝ =>
      (y : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I) := by
    have hs : Continuous fun t : ℝ => (c : ℂ) + t * Complex.I := by fun_prop
    have hs0 : ∀ t : ℝ, (c : ℂ) + t * Complex.I ≠ 0 := fun t h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact (hs.const_cpow (Or.inr hs0)).div hs hs0
  have hle : ‖∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I)‖ ≤
      ∫ t in (-T)..T, y ^ c * (2 * g t) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    exact intervalIntegral.integral_mono_on (by linarith) (hcont.norm.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_const.mul hgc)).intervalIntegrable _ _)
      (fun t _ => hpt t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint] at hle
  have hnorm2 : ‖(1 / (2 * (Real.pi : ℂ)) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  have hlog : Real.log (1 + T) ≤ Real.log 2 + Real.log T := by
    rw [← Real.log_mul (by norm_num) hT0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlogT : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hyc : 0 ≤ y ^ c := by positivity
  unfold PerronKernel.perronKernel
  rw [norm_mul, hnorm2]
  calc 1 / (2 * Real.pi) * ‖∫ t in (-T)..T,
        (y : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I)‖
      ≤ 1 / (2 * Real.pi) * (y ^ c * (2 * (2 * Real.log (1 + T)))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ y ^ c * (1 + Real.log T) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        have h1 : Real.log (1 + T) ≤ 1 + Real.log T := by linarith
        have h2 : 0 ≤ 1 + Real.log T := by
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)]
        have h3 : y ^ c * (2 * (2 * Real.log (1 + T))) ≤ y ^ c * (4 * (1 + Real.log T)) :=
          mul_le_mul_of_nonneg_left (by linarith) hyc
        have h4 := mul_nonneg (mul_nonneg hyc h2) (by linarith : (0 : ℝ) ≤ 2 * Real.pi - 4)
        nlinarith

section PerronErrors

open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)

open Asymptotics Filter MeasureTheory in
/-- There is `C > 0` such that, for `1 < c ≤ 3`, `∑ₙ Λ(n) n^{-c}` converges with sum at most
`C / (c - 1)`. -/
private theorem vonMangoldt_rpow_summable_le : ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 1 < c → c ≤ 3 →
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ)) ^ c) ∧
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ)) ^ c ≤ C / (c - 1) := by
  let B := log 4 + 4
  have hB : 0 < B := by unfold B; positivity
  have hψ (t : ℝ) (ht : 0 ≤ t) : (∑ n ∈ Icc 1 ⌊t⌋₊, vonMangoldt n) ≤ B * t := by
    have h := Chebyshev.psi_le_const_mul_self ht
    rw [Chebyshev.psi, ← Icc_succ_left_eq_Ioc] at h
    exact h
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, vonMangoldt k) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    apply IsBigO.of_bound B
    refine Eventually.of_forall fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
    simpa only [Nat.floor_natCast] using hψ n (Nat.cast_nonneg _)
  refine ⟨3 * B, by positivity, ?_⟩
  intro c hc hc'
  have hc0 : 0 < c := by linarith
  let f (n : ℕ) := (vonMangoldt n : ℂ)
  have hs : 1 < (c : ℂ).re := hc
  have he : HasSum (fun n : ℕ => vonMangoldt n * (1 / (n : ℝ)) ^ c) (LSeries f c).re := by
    have h : HasSum (LSeries.term f c) (LSeries f c) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).LSeriesHasSum
    refine (Complex.reCLM.hasSum h).congr_fun ?_
    intro n
    change _ = (LSeries.term f c n).re
    by_cases hn : n = 0
    · simp [hn, LSeries.term_def]
    rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (by positivity), Complex.div_ofReal_re,
      Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
    simp [f, div_eq_mul_inv]
  refine ⟨he.summable, ?_⟩
  rw [he.tsum_eq]
  refine (Complex.re_le_norm _).trans ?_
  have hint : IntegrableOn (fun t : ℝ => B * t ^ (-c)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -c < -1) one_pos).const_mul B
  have hval : ∫ t : ℝ in Set.Ioi 1, B * t ^ (-c) = B / (c - 1) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -c < -1) one_pos,
      Real.one_rpow, show -c + 1 = -(c - 1) by ring, neg_div_neg_eq, mul_one_div]
  change ‖LSeries (fun n => (vonMangoldt n : ℂ)) (c : ℂ)‖ ≤ _
  rw [LSeries_eq_mul_integral_of_nonneg (fun n => vonMangoldt n) zero_le_one hs hO
      (fun _ => vonMangoldt_nonneg), norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  refine le_trans (b := c * (B / (c - 1))) ?_ (by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hB.le) (by linarith))
  apply mul_le_mul_of_nonneg_left _ hc0.le
  rw [← hval]
  apply norm_integral_le_of_norm_le hint
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg),
    Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  refine (mul_le_mul_of_nonneg_right (hψ t ht0.le) (by positivity)).trans_eq ?_
  rw [mul_assoc, mul_comm t, ← Real.rpow_add_one ht0.ne']
  simp

/-- The `n` near `x`: there is `C > 0` such that for every real `x ≥ 2`,
`∑_{1 ≤ n ≤ 2⌊x⌋ + 2, |n - x| ≥ 1} Λ(n) / |n - x| ≤ C (log x) ^ 2`. -/
private theorem sum_vonMangoldt_near_le : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ (Finset.Icc 1 (2 * ⌊x⌋₊ + 2)).filter (fun n : ℕ => 1 ≤ |(n : ℝ) - x|),
      ArithmeticFunction.vonMangoldt n / |(n : ℝ) - x| ≤ C * Real.log x ^ 2 := by
  refine ⟨72, by norm_num, ?_⟩
  intro x hx
  let m := ⌊x⌋₊
  let N := 4 * m + 4
  let S := (Icc 1 (2 * m + 2)).filter (fun n : ℕ => 1 ≤ |(n : ℝ) - x|)
  -- Odd indices encode the left-hand side of x and even indices the right-hand side.
  let j (n : ℕ) := if n ≤ m then 2 * (m - n) + 1 else 2 * (n - m)
  have hinj : Function.Injective j := by
    intro a b hab
    unfold j at hab
    split_ifs at hab <;> omega
  have hj (n : ℕ) (hn : n ∈ S) : j n ∈ Icc 1 N := by
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    rw [mem_Icc]
    unfold j N
    split <;> omega
  have hx0 : 0 < x := by linarith
  have hm : (m : ℝ) ≤ x := Nat.floor_le hx0.le
  have hm' : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have hl : 1 / 2 ≤ log x := by linarith [Real.log_two_gt_d9]
  have hl0 : 0 ≤ log x := by linarith
  have hjle (n : ℕ) (h : 1 ≤ |(n : ℝ) - x|) : (j n : ℝ) ≤ 4 * |(n : ℝ) - x| := by
    unfold j
    split_ifs with hn
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn]
      push_cast
      linarith [(abs_le.mp (le_refl |(n : ℝ) - x|)).1]
    · rw [Nat.cast_mul, Nat.cast_sub (not_le.mp hn).le]
      push_cast
      linarith [le_abs_self ((n : ℝ) - x)]
  have hsize (n : ℕ) (hn : n ∈ S) : vonMangoldt n ≤ 3 * log x := by
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    have hn : (n : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast hn₂
    refine vonMangoldt_le_log.trans ((Real.log_le_log
      (by exact_mod_cast hn₁ : (0 : ℝ) < n) (show (n : ℝ) ≤ 2 ^ 2 * x by linarith)).trans ?_)
    rw [log_mul (by norm_num) hx0.ne', log_pow]
    norm_num
    linarith
  have hh : (harmonic N : ℝ) ≤ 6 * log x := by
    have hN : (N : ℝ) ≤ 2 ^ 3 * x := by unfold N; push_cast; linarith
    have he := Real.log_le_log (by unfold N; positivity : 0 < (N : ℝ)) hN
    rw [log_mul (by norm_num) hx0.ne', log_pow] at he
    push_cast at he
    linarith [harmonic_le_one_add_log N]
  calc
    _ ≤ ∑ n ∈ S, 12 * log x * (j n : ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hd := (mem_filter.mp hn).2
      have hp : (0 : ℝ) < j n := by exact_mod_cast (mem_Icc.mp (hj n hn)).1
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hp]
      refine (mul_le_mul (hsize n hn) (hjle n hd) hp.le (by positivity)).trans_eq ?_
      ring
    _ = 12 * log x * ∑ k ∈ S.image j, (k : ℝ)⁻¹ := by
      rw [sum_image hinj.injOn, mul_sum]
    _ ≤ 12 * log x * ∑ k ∈ Icc 1 N, (k : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hj) fun _ _ _ => by positivity
    _ = 12 * log x * (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 12 * log x * (6 * log x) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

private theorem perron_off_diagonal {x y c T : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : y ≠ x) (hc : 0 < c) (hT : 0 < T) :
    ‖(if y ≤ x then (1 : ℂ) else 0) - PerronKernel.perronKernel (x / y) c T‖ ≤
      (x / y) ^ c / |log (x / y)| / T := by
  have hne : x / y ≠ 1 := fun h => hxy ((div_eq_one_iff_eq hy.ne').mp h).symm
  have hiff : y ≤ x ↔ 1 < x / y := by
    rw [one_lt_div hy]
    exact ⟨fun h => lt_of_le_of_ne h hxy, le_of_lt⟩
  rw [norm_sub_rev]
  simp only [hiff]
  refine (PerronKernel.perron_bound (div_pos hx hy) hne hc hT).trans ?_
  rw [← Real.rpow_def_of_pos (div_pos hx hy)]
  exact div_le_self (by positivity) (one_le_two.trans Real.two_le_pi)

-- Outside [x/2, 2x] the logarithm in the denominator stays bounded away from zero.
private theorem perron_far {x y c T : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (hxc : x ^ c ≤ 3 * x) (hT : 0 < T) (hfar : ¬(x / 2 ≤ y ∧ y ≤ 2 * x)) :
    ‖(if y ≤ x then (1 : ℂ) else 0) - PerronKernel.perronKernel (x / y) c T‖ ≤
      6 * (x / T) * (1 / y) ^ c := by
  have hne : y ≠ x := by rintro rfl; exact hfar ⟨by linarith, by linarith⟩
  have hlog : 1 / 2 ≤ |log (x / y)| := by
    by_cases h : x / 2 ≤ y
    · have h' : 2 ≤ y / x := (le_div_iff₀ hx).mpr (not_le.mp (fun a => hfar ⟨h, a⟩)).le
      have hl := Real.log_le_log (by norm_num) h'
      rw [← inv_div y x, Real.log_inv, abs_neg]
      linarith [Real.log_two_gt_d9, le_abs_self (log (y / x))]
    · have h' : 2 ≤ x / y := (le_div_iff₀ hy).mpr (by linarith)
      exact (show 1 / 2 ≤ log 2 by linarith [Real.log_two_gt_d9]).trans
        ((Real.log_le_log (by norm_num) h').trans (le_abs_self _))
  have hpow : (x / y) ^ c ≤ 3 * x * (1 / y) ^ c := by
    rw [Real.div_rpow hx.le hy.le, Real.div_rpow zero_le_one hy.le, one_rpow, mul_one_div]
    exact div_le_div_of_nonneg_right hxc (by positivity)
  refine (perron_off_diagonal hx hy hne hc hT).trans ?_
  calc
    _ ≤ 3 * x * (1 / y) ^ c / (1 / 2) / T := by gcongr
    _ = _ := by ring

private theorem perron_ratio_le {x y c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hc' : c ≤ 3) (h : x / 2 ≤ y) : (x / y) ^ c ≤ 8 := by
  calc
    _ ≤ (2 : ℝ) ^ c := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hy).mpr (by linarith)) hc.le
    _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hc'
    _ = 8 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

-- In the central range the singular factor is controlled by the distance from x.
private theorem perron_middle {x y c T : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hc' : c ≤ 3) (hT : 0 < T) (hlo : x / 2 ≤ y) (hhi : y ≤ 2 * x)
    (hd : 1 ≤ |y - x|) :
    ‖(if y ≤ x then (1 : ℂ) else 0) - PerronKernel.perronKernel (x / y) c T‖ ≤
      16 * (x / T) / |y - x| := by
  have hne : y ≠ x := by intro h; rw [h, sub_self, abs_zero] at hd; norm_num at hd
  have hlog : |y - x| / (2 * x) ≤ |log (x / y)| := by
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      refine (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hy hhi).trans ?_
      rw [sub_div, div_self hy.ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hx hy), neg_le_abs (log (x / y))]
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      refine (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hx (by linarith : x ≤ 2 * x)).trans ?_
      rw [sub_div, div_self hx.ne', ← inv_div]
      exact (Real.one_sub_inv_le_log_of_pos (div_pos hx hy)).trans (le_abs_self _)
  have hd' : 0 < |y - x| := zero_lt_one.trans_le hd
  refine (perron_off_diagonal hx hy hne hc hT).trans ?_
  calc
    _ ≤ 8 / (|y - x| / (2 * x)) / T := by
      gcongr
      exact perron_ratio_le hx hy hc hc' hlo
    _ = _ := by field_simp; ring

private noncomputable def nearIndices (x : ℝ) :=
  (Icc 1 (2 * ⌊x⌋₊ + 2)).filter (fun n : ℕ => 1 ≤ |(n : ℝ) - x|)

private noncomputable def adjacentIndices (x : ℝ) : Finset ℕ := {⌊x⌋₊, ⌊x⌋₊ + 1}

private theorem perron_pointwise {x c T : ℝ} (hx : 2 ≤ x) (hc : 1 ≤ c) (hc' : c ≤ 3)
    (hxc : x ^ c ≤ 3 * x) (hT : 2 ≤ T) (hTx : T ≤ 2 * x) (n : ℕ) :
    vonMangoldt n * ‖(if (n : ℝ) ≤ x then (1 : ℂ) else 0) -
        PerronKernel.perronKernel (x / n) c T + PerronKernel.perronKernel (1 / n) c T‖ ≤
      (6 * (x / T) + (1 + log T)) * (vonMangoldt n * (1 / (n : ℝ)) ^ c) +
      (if n ∈ nearIndices x then 16 * (x / T) * (vonMangoldt n / |(n : ℝ) - x|) else 0) +
      (if n ∈ adjacentIndices x then 68 * log x ^ 2 else 0) := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hc0 : 0 < c := by linarith
  have hΛ : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  let a := vonMangoldt n * (1 / (n : ℝ)) ^ c
  let b := if n ∈ nearIndices x then 16 * (x / T) * (vonMangoldt n / |(n : ℝ) - x|) else 0
  let d := if n ∈ adjacentIndices x then 68 * log x ^ 2 else 0
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; split <;> positivity
  have hd : 0 ≤ d := by unfold d; split <;> positivity
  by_cases hn : n = 0
  · subst n
    simp only [ArithmeticFunction.map_zero, zero_mul, mul_zero, zero_div, zero_add]
    split <;> positivity
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let F := (if (n : ℝ) ≤ x then (1 : ℂ) else 0) - PerronKernel.perronKernel (x / n) c T
  let G := PerronKernel.perronKernel (1 / (n : ℝ)) c T
  have hG : vonMangoldt n * ‖G‖ ≤ (1 + log T) * a := by
    refine (mul_le_mul_of_nonneg_left (norm_perronKernel_le (by positivity : 0 < 1 / (n : ℝ))
      hc hT) hΛ).trans_eq ?_
    unfold a; ring
  have hF : vonMangoldt n * ‖F‖ ≤ 6 * (x / T) * a + b + d := by
    have he : 0 ≤ 6 * (x / T) * a := by positivity
    by_cases hmid : x / 2 ≤ n ∧ (n : ℝ) ≤ 2 * x
    · by_cases hdist : 1 ≤ |(n : ℝ) - x|
      · have hm : n ∈ nearIndices x := by
          have hk : n ≤ 2 * ⌊x⌋₊ + 2 := by
            have : (n : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one x]
            exact_mod_cast this
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, hk⟩, hdist⟩
        refine le_trans ?_ ((le_add_of_nonneg_left he).trans (le_add_of_nonneg_right hd))
        unfold b
        rw [ite_eq_left hm]
        refine (mul_le_mul_of_nonneg_left
          (perron_middle hx0 hn0 hc0 hc' hT0 hmid.1 hmid.2 hdist) hΛ).trans_eq ?_
        ring
      · have hm : n ∈ adjacentIndices x := by
          have hh := abs_lt.mp (not_le.mp hdist)
          have hlo : ⌊x⌋₊ < n + 1 := (Nat.floor_lt hx0.le).mpr (by push_cast; linarith)
          have hhi : n < ⌊x⌋₊ + 2 := by
            have : (n : ℝ) < (⌊x⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one x]
            exact_mod_cast this
          simp only [adjacentIndices, mem_insert, mem_singleton]; omega
        refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg he hb))
        unfold d
        rw [ite_eq_left hm]
        have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
        have hl : 1 / 2 ≤ log x := by linarith [Real.log_two_gt_d9]
        have hlogT : log T ≤ 2 * log x := by
          have h := Real.log_le_log hT0 hTx
          rw [log_mul (by norm_num) hx0.ne'] at h
          linarith
        have hlogn : vonMangoldt n ≤ 2 * log x := by
          have h := Real.log_le_log hn0 hmid.2
          rw [log_mul (by norm_num) hx0.ne'] at h
          exact vonMangoldt_le_log.trans (by linarith)
        have hkernel : ‖F‖ ≤ 34 * log x := by
          have hi : ‖(if (n : ℝ) ≤ x then (1 : ℂ) else 0)‖ ≤ 1 := by split <;> simp
          have h0 : 0 ≤ 1 + log T := by linarith [log_nonneg (by linarith : 1 ≤ T)]
          have hk := (norm_perronKernel_le (div_pos hx0 hn0) hc hT).trans
            (mul_le_mul_of_nonneg_right (perron_ratio_le hx0 hn0 hc0 hc' hmid.1) h0)
          refine (norm_sub_le ..).trans ?_
          linarith
        exact (mul_le_mul hlogn hkernel (norm_nonneg _) (by linarith)).trans_eq (by ring)
    · refine le_trans ?_ ((le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right hd))
      refine (mul_le_mul_of_nonneg_left (perron_far hx0 hn0 hc0 hxc hT0 hmid) hΛ).trans_eq ?_
      unfold a; ring
  refine (mul_le_mul_of_nonneg_left (norm_add_le F G) hΛ).trans ?_
  change _ ≤ (6 * (x / T) + (1 + log T)) * a + b + d
  linarith only [hF, hG]

/-- The Perron errors summed with the weights `Λ(n)`: there is `C > 0` such that for all reals
`2 ≤ x` and `2 ≤ T ≤ 2 x`, with `K(y) = perronKernel y (1 + 1 / log x) T`, the series
`∑ₙ Λ(n) |[n ≤ x] - K(x / n) + K(1 / n)|` converges, with sum at most `C (x / T) (log x) ^ 2`. -/
private theorem perron_error_sum : ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → T ≤ 2 * x →
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n *
      ‖(if (n : ℝ) ≤ x then (1 : ℂ) else 0) -
        PerronKernel.perronKernel (x / n) (1 + 1 / Real.log x) T +
        PerronKernel.perronKernel (1 / n) (1 + 1 / Real.log x) T‖) ∧
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n *
      ‖(if (n : ℝ) ≤ x then (1 : ℂ) else 0) -
        PerronKernel.perronKernel (x / n) (1 + 1 / Real.log x) T +
        PerronKernel.perronKernel (1 / n) (1 + 1 / Real.log x) T‖ ≤
      C * (x / T) * Real.log x ^ 2 := by
  obtain ⟨C₁, hC₁, hΛ⟩ := vonMangoldt_rpow_summable_le
  obtain ⟨C₂, hC₂, hnear⟩ := sum_vonMangoldt_near_le
  refine ⟨20 * C₁ + 16 * C₂ + 272, by positivity, ?_⟩
  intro x T hx hT hTx
  let c := 1 + 1 / log x
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have hl : 1 / 2 ≤ log x := by linarith [Real.log_two_gt_d9]
  have hl0 : 0 < log x := by linarith
  have hc : 1 < c := lt_add_of_pos_right _ (by positivity)
  have hc' : c ≤ 3 := by
    unfold c
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hl]
  have hxc : x ^ c ≤ 3 * x := by
    rw [show c = 1 + 1 / log x by rfl, Real.rpow_add hx0, Real.rpow_one,
      Real.rpow_def_of_pos hx0, mul_one_div, div_self hl0.ne', mul_comm]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hx0.le
  let M := 6 * (x / T) + (1 + log T)
  let f (n : ℕ) := vonMangoldt n * (1 / (n : ℝ)) ^ c
  let g (n : ℕ) := if n ∈ nearIndices x then 16 * (x / T) *
    (vonMangoldt n / |(n : ℝ) - x|) else 0
  let h (n : ℕ) := if n ∈ adjacentIndices x then 68 * log x ^ 2 else 0
  let E (n : ℕ) := vonMangoldt n * ‖(if (n : ℝ) ≤ x then (1 : ℂ) else 0) -
    PerronKernel.perronKernel (x / n) c T + PerronKernel.perronKernel (1 / n) c T‖
  obtain ⟨hf, hf'⟩ := hΛ c hc hc'
  have hg : HasSum g (∑ n ∈ nearIndices x, g n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by simp [g, hn]
  have hh : HasSum h (∑ n ∈ adjacentIndices x, h n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by simp [h, hn]
  have hsum := ((hf.hasSum.mul_left M).add hg).add hh
  have hle (n : ℕ) : E n ≤ M * f n + g n + h n :=
    perron_pointwise hx hc.le hc' hxc hT hTx n
  have hE : Summable E := hsum.summable.of_nonneg_of_le
    (fun _ => mul_nonneg vonMangoldt_nonneg (norm_nonneg _)) hle
  refine ⟨hE, (hE.tsum_le_tsum hle hsum.summable).trans ?_⟩
  rw [hsum.tsum_eq]
  have hxt : 1 / 2 ≤ x / T := (le_div_iff₀ hT0).mpr (by linarith)
  have h1 : M * ∑' n, f n ≤ 20 * C₁ * (x / T) * log x ^ 2 := by
    have hlogT : log T ≤ 2 * log x := by
      have h := Real.log_le_log hT0 hTx
      rw [log_mul (by norm_num) hx0.ne'] at h
      linarith
    have hM : M ≤ 20 * (x / T) * log x := by
      unfold M
      linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ x / T by positivity),
        mul_le_mul_of_nonneg_right hxt hl0.le]
    have hf'' : ∑' n, f n ≤ C₁ * log x := by
      refine hf'.trans_eq ?_
      simp [c, div_eq_mul_inv]
    exact (mul_le_mul hM hf'' (tsum_nonneg (fun n => mul_nonneg vonMangoldt_nonneg
      (by positivity))) (by positivity)).trans_eq (by ring)
  have h2 : ∑ n ∈ nearIndices x, g n ≤ 16 * C₂ * (x / T) * log x ^ 2 := by
    calc
      _ = 16 * (x / T) * ∑ n ∈ nearIndices x, vonMangoldt n / |(n : ℝ) - x| := by
        rw [mul_sum]
        exact sum_congr rfl fun n hn => ite_eq_left hn
      _ ≤ 16 * (x / T) * (C₂ * log x ^ 2) :=
        mul_le_mul_of_nonneg_left (hnear x hx) (by positivity)
      _ = _ := by ring
  have h3 : ∑ n ∈ adjacentIndices x, h n ≤ 272 * (x / T) * log x ^ 2 := by
    have hcard : (adjacentIndices x).card ≤ 2 := by
      unfold adjacentIndices
      exact (card_insert_le _ _).trans (by rw [card_singleton])
    calc
      _ = ∑ _n ∈ adjacentIndices x, 68 * log x ^ 2 := sum_congr rfl fun _ hn => ite_eq_left hn
      _ = ((adjacentIndices x).card : ℝ) * (68 * log x ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (68 * log x ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hxt (sq_nonneg (log x))]
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

end PerronErrors

/-- **Truncated Perron formula.** There is `C > 0` such that for every Dirichlet character `χ`
and all reals `2 ≤ x` and `2 ≤ T ≤ 2 x`,
`‖ψ(x, χ) - perronIntegral χ x T‖ ≤ C (x / T) (log x) ^ 2`. -/
theorem perron_psiChar : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (χ : DirichletCharacter ℂ r) (x T : ℝ),
    2 ≤ x → 2 ≤ T → T ≤ 2 * x →
      ‖∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
        perronIntegral χ x T‖ ≤ C * (x / T) * Real.log x ^ 2 := by
  obtain ⟨C, hC, h⟩ := perron_error_sum
  refine ⟨C, hC, fun r χ x T hx hT hTx => ?_⟩
  obtain ⟨hsum, hle⟩ := h x T hx hT hTx
  rw [psiChar_sub_perronIntegral χ T hx]
  have hb : ∀ n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ n *
      ((if (n : ℝ) ≤ x then 1 else 0) -
        PerronKernel.perronKernel (x / n) (1 + 1 / Real.log x) T +
        PerronKernel.perronKernel (1 / n) (1 + 1 / Real.log x) T)‖ ≤
      ArithmeticFunction.vonMangoldt n *
      ‖(if (n : ℝ) ≤ x then (1 : ℂ) else 0) -
        PerronKernel.perronKernel (x / n) (1 + 1 / Real.log x) T +
        PerronKernel.perronKernel (1 / n) (1 + 1 / Real.log x) T‖ := by
    intro n
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    gcongr
    calc ArithmeticFunction.vonMangoldt n * ‖χ n‖ ≤ ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ n)
            ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt n := mul_one _
  exact (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hb)).trans
    ((hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hb).tsum_le_tsum hb hsum |>.trans hle)

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
