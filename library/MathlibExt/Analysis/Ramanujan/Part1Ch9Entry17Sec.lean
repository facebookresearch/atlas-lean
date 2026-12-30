/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Basic
public import MathlibExt.Analysis.Ramanujan.Part1Ch9Entry21Piseries2
public import MathlibExt.Analysis.Ramanujan.Part1Ch9Entry32Lambertdivisor
import MathlibExt.Analysis.Calculus.ArcsinDivSinIntegral
import MathlibExt.Analysis.Ramanujan.SinSinc

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 9

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch9

namespace Entry17Sec

open scoped Nat Real BigOperators Interval Polynomial ContDiff
open Asymptotics Filter Finset Topology MeasureTheory

open MathlibExt.Analysis.Ramanujan.SinSinc (sin_eq_mul_sinc)
open MetaMathlibExt (intervalIntegrable_log_tan summable_one_div_odd_sq tsum_sin_two_mul_odd_div_sq)

noncomputable section

def chapter9XLogAbsTan (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.log |Real.tan x|

private lemma entry17_cos_ne_zero (x : ℝ) (hx : |x| ≤ Real.pi / 4) : Real.cos x ≠ 0 := by
  have hxmem : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · have h1 : -(Real.pi / 2) < -(Real.pi / 4) := by linarith [Real.pi_pos]
      have h2 : -(Real.pi / 4) ≤ x := by
        have := neg_le_of_abs_le hx
        linarith
      linarith
    · have h1 : (Real.pi / 4) < (Real.pi / 2) := by linarith [Real.pi_pos]
      have h2 : x ≤ Real.pi / 4 := le_of_abs_le hx
      linarith
  exact ne_of_gt (Real.cos_pos_of_mem_Ioo hxmem)

private lemma entry17_tan_abs_le_one (x : ℝ) (hx : |x| ≤ Real.pi / 4) : |Real.tan x| ≤ 1 := by
  have hmem : ∀ y : ℝ, |y| ≤ Real.pi / 4 → y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro y hy
    have h1 := neg_le_of_abs_le hy
    have h2 := le_of_abs_le hy
    constructor <;> linarith [Real.pi_pos]
  have hmono := Real.strictMonoOn_tan
  have hxmem := hmem x hx
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have h4mem : (Real.pi / 4) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hn4mem : (-(Real.pi / 4)) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  rcases le_total 0 x with hx0 | hx0
  · have hx4 : x ≤ Real.pi / 4 := le_of_abs_le hx
    have h1 : (0 : ℝ) ≤ Real.tan x := by
      have h := hmono.monotoneOn h0mem hxmem hx0
      rwa [Real.tan_zero] at h
    have h2 : Real.tan x ≤ 1 := by
      have h := hmono.monotoneOn hxmem h4mem hx4
      rwa [Real.tan_pi_div_four] at h
    rw [abs_of_nonneg h1]
    exact h2
  · have hx4 : -(Real.pi / 4) ≤ x := neg_le_of_abs_le hx
    have h1 : (-1 : ℝ) ≤ Real.tan x := by
      have h := hmono.monotoneOn hn4mem hxmem hx4
      have htan4 : Real.tan (-(Real.pi / 4)) = -1 := by
        rw [Real.tan_neg, Real.tan_pi_div_four]
      rwa [htan4] at h
    have h2 : Real.tan x ≤ (0 : ℝ) := by
      have h := hmono.monotoneOn hxmem h0mem hx0
      rwa [Real.tan_zero] at h
    rw [abs_of_nonpos h2]
    linarith

private def entry17Ti2 (t : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((((2 * k + 1 : ℕ)) : ℝ) ^ 2)

/-- If `|u| ≤ 1` and `|c| ≤ 1`, then for every `k : ℕ` the series term
`u ^ (2k+1) * c / (2k+1)^2` has norm at most `1 / (2k+1)^2`. -/
private lemma entry17_odd_term_norm_le {u c : ℝ} (hu : |u| ≤ 1) (hc : |c| ≤ 1)
    (k : ℕ) :
    ‖u ^ (2 * k + 1) * c / ((((2 * k + 1 : ℕ)) : ℝ) ^ 2)‖ ≤
      (1 : ℝ) / ((((2 * k + 1 : ℕ)) : ℝ) ^ 2) := by
  have hDpos : (0 : ℝ) < ((((2 * k + 1 : ℕ)) : ℝ) ^ 2) := by positivity
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hDpos]
  have hpow : |u| ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
  have hnum : |u ^ (2 * k + 1) * c| ≤ 1 := by
    rw [abs_mul, abs_pow]
    calc |u| ^ (2 * k + 1) * |c| ≤ 1 * 1 :=
          mul_le_mul hpow hc (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  exact div_le_div_of_nonneg_right hnum (le_of_lt hDpos)

private lemma entry17Ti2_norm_le (t : ℝ) (ht : ‖t‖ ≤ 1) (k : ℕ) :
    ‖(-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((((2 * k + 1 : ℕ)) : ℝ) ^ 2)‖ ≤
      (1 : ℝ) / ((((2 * k + 1 : ℕ)) : ℝ) ^ 2) := by
  have ht1 : |t| ≤ 1 := by rwa [Real.norm_eq_abs] at ht
  have hneg : |(-1 : ℝ) ^ k| ≤ 1 := by simp
  rw [mul_comm ((-1 : ℝ) ^ k) (t ^ (2 * k + 1))]
  exact entry17_odd_term_norm_le ht1 hneg k

private lemma entry17Ti2_summable (t : ℝ) (ht : ‖t‖ ≤ 1) :
    Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((((2 * k + 1 : ℕ)) : ℝ) ^ 2)) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    (fun k => entry17Ti2_norm_le t ht k) summable_one_div_odd_sq

private lemma entry17Ti2_continuousOn :
    ContinuousOn entry17Ti2 (Set.Icc (-1 : ℝ) 1) := by
  apply continuousOn_tsum (fun n => ?_) summable_one_div_odd_sq (fun n x hx => ?_)
  · apply ContinuousOn.div_const
    apply ContinuousOn.mul continuousOn_const
    exact (continuous_pow (2 * n + 1)).continuousOn
  · have ht : ‖x‖ ≤ 1 := by
      rw [Set.mem_Icc] at hx
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    exact entry17Ti2_norm_le x ht n

private lemma entry17Ti2_term_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => (-1 : ℝ) ^ n * s ^ (2 * n + 1) / ((((2 * n + 1 : ℕ)) : ℝ) ^ 2))
      ((-1 : ℝ) ^ n * t ^ (2 * n) / (((2 * n + 1 : ℕ)) : ℝ)) t := by
  have hpow : HasDerivAt (fun s : ℝ => s ^ (2 * n + 1))
      ((((2 * n + 1 : ℕ)) : ℝ) * t ^ (2 * n)) t := by
    have h := hasDerivAt_pow (2 * n + 1) t
    have heq : (2 * n + 1) - 1 = 2 * n := by omega
    rwa [heq] at h
  have hmul := hpow.const_mul ((-1 : ℝ) ^ n)
  have hdiv := hmul.div_const ((((2 * n + 1 : ℕ)) : ℝ) ^ 2)
  have hsimp : (-1 : ℝ) ^ n * ((((2 * n + 1 : ℕ)) : ℝ) * t ^ (2 * n)) /
        ((((2 * n + 1 : ℕ)) : ℝ) ^ 2)
      = (-1 : ℝ) ^ n * t ^ (2 * n) / (((2 * n + 1 : ℕ)) : ℝ) := by
    field_simp
  rwa [hsimp] at hdiv

private lemma entry17Ti2_majorant (r : ℝ) (_hr0 : 0 < r) (n : ℕ)
    (y : ℝ) (hy : y ∈ Set.Ioo (-r) r) :
    ‖(-1 : ℝ) ^ n * y ^ (2 * n) / (((2 * n + 1 : ℕ)) : ℝ)‖ ≤ (r ^ 2) ^ n := by
  have hyr : ‖y‖ < r := by
    rw [Real.norm_eq_abs, abs_lt]
    rw [Set.mem_Ioo] at hy
    constructor <;> linarith [hy.1, hy.2]
  have hneg : ‖(-1 : ℝ) ^ n‖ = 1 := by simp
  have hDpos : (0 : ℝ) < ((((2 * n + 1 : ℕ)) : ℝ)) := by positivity
  have hD : ‖((((2 * n + 1 : ℕ)) : ℝ))‖ = ((((2 * n + 1 : ℕ)) : ℝ)) :=
    abs_of_nonneg (le_of_lt hDpos)
  rw [norm_div, norm_mul, hneg, norm_pow, hD, one_mul]
  have hpow_le : ‖y‖ ^ (2 * n) ≤ r ^ (2 * n) :=
    pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hyr) _
  have hD1 : (1 : ℝ) ≤ ((((2 * n + 1 : ℕ)) : ℝ)) := by
    have hle : 1 ≤ 2 * n + 1 := by omega
    exact_mod_cast hle
  calc ‖y‖ ^ (2 * n) / ((((2 * n + 1 : ℕ)) : ℝ))
      ≤ r ^ (2 * n) / ((((2 * n + 1 : ℕ)) : ℝ)) :=
        div_le_div_of_nonneg_right hpow_le (le_of_lt hDpos)
    _ ≤ r ^ (2 * n) := div_le_self (by positivity) hD1
    _ = (r ^ 2) ^ n := by rw [pow_mul]

private lemma entry17Ti2_hasDerivAt_of_mem {r y : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hy : y ∈ Set.Ioo (-r) r) :
    HasDerivAt entry17Ti2
      (∑' n : ℕ, (-1 : ℝ) ^ n * y ^ (2 * n) / (((2 * n + 1 : ℕ)) : ℝ)) y := by
  have hu : Summable (fun n : ℕ => (r ^ 2) ^ n) := by
    apply summable_geometric_of_norm_lt_one
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hr0, hr1]
  have hopen : IsOpen (Set.Ioo (-r : ℝ) r) := isOpen_Ioo
  have hpre : IsPreconnected (Set.Ioo (-r : ℝ) r) := isPreconnected_Ioo
  have hderiv : ∀ n : ℕ, ∀ z ∈ Set.Ioo (-r : ℝ) r,
      HasDerivAt
        (fun s : ℝ =>
          (-1 : ℝ) ^ n * s ^ (2 * n + 1) / ((((2 * n + 1 : ℕ)) : ℝ) ^ 2))
        ((-1 : ℝ) ^ n * z ^ (2 * n) / (((2 * n + 1 : ℕ)) : ℝ)) z :=
    fun n z _ => entry17Ti2_term_hasDerivAt n z
  have hbound : ∀ n : ℕ, ∀ z ∈ Set.Ioo (-r : ℝ) r,
      ‖(-1 : ℝ) ^ n * z ^ (2 * n) / (((2 * n + 1 : ℕ)) : ℝ)‖ ≤ (r ^ 2) ^ n :=
    fun n z hz => entry17Ti2_majorant r hr0 n z hz
  have hy0 : (0 : ℝ) ∈ Set.Ioo (-r : ℝ) r := by simp [Set.mem_Ioo, hr0]
  have hsum0 : Summable (fun n : ℕ => (-1 : ℝ) ^ n * (0 : ℝ) ^ (2 * n + 1) /
      ((((2 * n + 1 : ℕ)) : ℝ) ^ 2)) := by
    have h0 : ‖(0 : ℝ)‖ ≤ 1 := by simp
    exact entry17Ti2_summable 0 h0
  exact hasDerivAt_tsum_of_isPreconnected hu hopen hpre hderiv hbound hy0 hsum0 hy

private lemma entry17Ti2_hasDerivAt_arctan_div {y : ℝ} (hy : ‖y‖ < 1)
    (hy0 : y ≠ 0) :
    HasDerivAt entry17Ti2 (Real.arctan y / y) y := by
  have hr1 : (‖y‖ + 1) / 2 < 1 := by
    have hnn : (0 : ℝ) ≤ ‖y‖ := norm_nonneg _
    linarith [hy]
  have hr0 : (0 : ℝ) < (‖y‖ + 1) / 2 := by
    have hnn : (0 : ℝ) ≤ ‖y‖ := norm_nonneg _
    linarith
  have habs : |y| < (‖y‖ + 1) / 2 := by
    rw [← Real.norm_eq_abs]
    linarith [hy]
  rw [abs_lt] at habs
  have hymem : y ∈ Set.Ioo (-((‖y‖ + 1) / 2)) ((‖y‖ + 1) / 2) := by
    rw [Set.mem_Ioo]
    constructor <;> linarith [habs.1, habs.2]
  have hF := entry17Ti2_hasDerivAt_of_mem hr0 hr1 hymem
  have harctan := Real.hasSum_arctan (x := y) hy
  have hterm : (fun n : ℕ => (-1 : ℝ) ^ n * y ^ (2 * n) / (((2 * n + 1 : ℕ)) : ℝ))
      = (fun n : ℕ => ((-1 : ℝ) ^ n * y ^ (2 * n + 1) /
        (((2 * n + 1 : ℕ)) : ℝ)) * y⁻¹) := by
    funext n
    have hne : ((((2 * n + 1 : ℕ)) : ℝ)) ≠ 0 := ne_of_gt (by positivity)
    have hpow : y ^ (2 * n + 1) = y ^ (2 * n) * y := by
      rw [show 2 * n + 1 = (2 * n) + 1 by ring, pow_succ]
    rw [hpow]
    field_simp
  have hsum_eq : (∑' n : ℕ, (-1 : ℝ) ^ n * y ^ (2 * n) / (((2 * n + 1 : ℕ)) : ℝ))
      = (∑' n : ℕ, (-1 : ℝ) ^ n * y ^ (2 * n + 1) /
        (((2 * n + 1 : ℕ)) : ℝ)) / y := by
    rw [hterm, harctan.summable.tsum_mul_right, div_eq_mul_inv]
  have hGval : (∑' n : ℕ, (-1 : ℝ) ^ n * y ^ (2 * n + 1) /
      (((2 * n + 1 : ℕ)) : ℝ)) = Real.arctan y := harctan.tsum_eq
  rw [hsum_eq, hGval] at hF
  exact hF

private lemma entry17_left_eq_Ti2 (x : ℝ) :
    (∑' k : ℕ, Entry32Lambertdivisor.chapter9Entry19TanTerm x k) = entry17Ti2 (Real.tan x) := by
  unfold entry17Ti2 Entry32Lambertdivisor.chapter9Entry19TanTerm
  rfl

private lemma entry17_tan_mem_Ioo_pos {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    Real.tan x ∈ Set.Ioo 0 1 := by
  have hmono := Real.strictMonoOn_tan
  have hpi := Real.pi_pos
  rw [Set.mem_Ioo] at hx
  have hxmem : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hx.1, hx.2]
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hpi]
  have h4mem : (Real.pi / 4) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hpi]
  have h1 : (0 : ℝ) < Real.tan x := by
    have h := hmono h0mem hxmem hx.1
    rwa [Real.tan_zero] at h
  have h2 : Real.tan x < 1 := by
    have h := hmono hxmem h4mem hx.2
    rwa [Real.tan_pi_div_four] at h
  exact ⟨h1, h2⟩

/-- For `0 < t ≤ π/4`, both `sin t` and `cos t` are positive. -/
private lemma entry17_sin_cos_pos {t : ℝ} (ht : t ∈ Set.Ioc 0 (Real.pi / 4)) :
    0 < Real.sin t ∧ 0 < Real.cos t := by
  have hpi := Real.pi_pos
  rw [Set.mem_Ioc] at ht
  exact ⟨Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith),
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩

private lemma entry17_L_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    HasDerivAt (fun y : ℝ => entry17Ti2 (Real.tan y))
      (x / (Real.sin x * Real.cos x)) x := by
  have hpi := Real.pi_pos
  have hmem := hx
  rw [Set.mem_Ioo] at hx
  have htan := entry17_tan_mem_Ioo_pos hmem
  rw [Set.mem_Ioo] at htan
  have hnorm : ‖Real.tan x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [htan.1, htan.2]
  have htan0 : Real.tan x ≠ 0 := ne_of_gt htan.1
  obtain ⟨hsin, hcos⟩ := entry17_sin_cos_pos (Set.Ioo_subset_Ioc_self hmem)
  have houter := entry17Ti2_hasDerivAt_arctan_div hnorm htan0
  have hinner := Real.hasDerivAt_tan (ne_of_gt hcos)
  have hcomp := houter.comp x hinner
  have harctan : Real.arctan (Real.tan x) = x :=
    Real.arctan_tan (by linarith) (by linarith)
  rw [harctan] at hcomp
  have htan_eq : Real.tan x = Real.sin x / Real.cos x :=
    Real.tan_eq_sin_div_cos x
  have hsimp : (x / Real.tan x) * (1 / Real.cos x ^ 2)
      = x / (Real.sin x * Real.cos x) := by
    rw [htan_eq]
    field_simp
  rw [hsimp] at hcomp
  exact hcomp

private lemma entry17_tan_continuousOn_Icc :
    ContinuousOn Real.tan (Set.Icc 0 (Real.pi / 4)) := by
  have hsub : Set.Icc (0 : ℝ) (Real.pi / 4)
      ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro y hy
    rw [Set.mem_Icc] at hy
    rw [Set.mem_Ioo]
    constructor <;> linarith [Real.pi_pos, hy.1, hy.2]
  exact Real.continuousOn_tan_Ioo.mono hsub

private lemma entry17_L_continuousOn :
    ContinuousOn (fun y : ℝ => entry17Ti2 (Real.tan y))
      (Set.Icc 0 (Real.pi / 4)) := by
  apply entry17Ti2_continuousOn.comp entry17_tan_continuousOn_Icc
  intro y hy
  rw [Set.mem_Icc] at hy
  have habs : |y| ≤ Real.pi / 4 := by
    rw [abs_of_nonneg hy.1]
    exact hy.2
  have htan := entry17_tan_abs_le_one y habs
  rw [Set.mem_Icc]
  exact abs_le.mp htan

private lemma entry17_L_zero : entry17Ti2 (Real.tan 0) = 0 := by
  rw [Real.tan_zero]
  unfold entry17Ti2
  have hzero : (fun n : ℕ => (-1 : ℝ) ^ n * (0 : ℝ) ^ (2 * n + 1) /
      ((((2 * n + 1 : ℕ)) : ℝ) ^ 2)) = fun _ => 0 := by
    funext n
    have hz : (0 : ℝ) ^ (2 * n + 1) = 0 := zero_pow (by omega)
    rw [hz]
    simp
  rw [hzero, tsum_zero]

private lemma entry17_sinc_pos_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 4)) : 0 < Real.sinc θ := by
  rcases Set.mem_Icc.mp hθ with ⟨hθ0, hθ4⟩
  apply Real.sinc_pos
  rw [abs_of_nonneg hθ0]
  linarith [Real.pi_pos]

private def entry17XG (x : ℝ) : ℝ :=
  x * Real.log x + x * Real.log (Real.sinc x) - x * Real.log (Real.cos x)

private lemma entry17XG_continuousOn :
    ContinuousOn entry17XG (Set.Icc 0 (Real.pi / 4)) := by
  have hA : ContinuousOn (fun x : ℝ => x * Real.log x)
      (Set.Icc 0 (Real.pi / 4)) :=
    Real.continuous_mul_log.continuousOn
  have hsinc_on : ContinuousOn Real.sinc (Set.Icc 0 (Real.pi / 4)) :=
    Real.continuous_sinc.continuousOn
  have hlog_sinc_on : ContinuousOn (fun x : ℝ => Real.log (Real.sinc x))
      (Set.Icc 0 (Real.pi / 4)) :=
    Real.continuousOn_log.comp hsinc_on (fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt (entry17_sinc_pos_of_mem_Icc hx))
  have hB : ContinuousOn (fun x : ℝ => x * Real.log (Real.sinc x))
      (Set.Icc 0 (Real.pi / 4)) :=
    continuousOn_id.mul hlog_sinc_on
  have hcos_on : ContinuousOn Real.cos (Set.Icc 0 (Real.pi / 4)) :=
    Real.continuous_cos.continuousOn
  have hlog_cos_on : ContinuousOn (fun x : ℝ => Real.log (Real.cos x))
      (Set.Icc 0 (Real.pi / 4)) := by
    apply Real.continuousOn_log.comp hcos_on
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [Set.mem_Icc] at hx
    have habs : |x| ≤ Real.pi / 4 := by
      rw [abs_of_nonneg hx.1]
      exact hx.2
    exact entry17_cos_ne_zero x habs
  have hC : ContinuousOn (fun x : ℝ => x * Real.log (Real.cos x))
      (Set.Icc 0 (Real.pi / 4)) :=
    continuousOn_id.mul hlog_cos_on
  unfold entry17XG
  exact (hA.add hB).sub hC

private lemma entry17_X_eq_XG_on (x : ℝ) (hx : x ∈ Set.Icc 0 (Real.pi / 4)) :
    chapter9XLogAbsTan x = entry17XG x := by
  rw [Set.mem_Icc] at hx
  by_cases h0 : x = 0
  · subst h0
    unfold chapter9XLogAbsTan entry17XG
    simp
  · have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
    obtain ⟨hsin, hcos⟩ := entry17_sin_cos_pos ⟨hpos, hx.2⟩
    have htan : 0 < Real.tan x := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos hsin hcos
    have hsinc : 0 < Real.sinc x := entry17_sinc_pos_of_mem_Icc ⟨hx.1, hx.2⟩
    unfold chapter9XLogAbsTan entry17XG
    simp only [h0, ite_false]
    rw [abs_of_pos htan]
    have hsin_eq := sin_eq_mul_sinc x
    have hlogsin : Real.log (Real.sin x)
        = Real.log x + Real.log (Real.sinc x) := by
      rw [hsin_eq, Real.log_mul h0 (ne_of_gt hsinc)]
    have hlogtan : Real.log (Real.tan x)
        = Real.log (Real.sin x) - Real.log (Real.cos x) := by
      rw [Real.tan_eq_sin_div_cos,
        Real.log_div (ne_of_gt hsin) (ne_of_gt hcos)]
    rw [hlogtan, hlogsin]
    ring

private lemma entry17_X_continuousOn :
    ContinuousOn chapter9XLogAbsTan (Set.Icc 0 (Real.pi / 4)) :=
  entry17XG_continuousOn.congr entry17_X_eq_XG_on

private lemma entry17_X_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    HasDerivAt chapter9XLogAbsTan
      (Real.log (Real.tan x) + x / (Real.sin x * Real.cos x)) x := by
  have hmem := hx
  have htanmem := entry17_tan_mem_Ioo_pos hmem
  rw [Set.mem_Ioo] at htanmem
  have htan0 : Real.tan x ≠ 0 := ne_of_gt htanmem.1
  obtain ⟨hsin, hcos⟩ := entry17_sin_cos_pos (Set.Ioo_subset_Ioc_self hmem)
  have hEq : chapter9XLogAbsTan =ᶠ[𝓝 x]
      (fun y : ℝ => y * Real.log (Real.tan y)) := by
    have hnhds : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ 𝓝 x :=
      isOpen_Ioo.mem_nhds hmem
    filter_upwards [hnhds] with y hymem
    have htanmem_y := entry17_tan_mem_Ioo_pos hymem
    rw [Set.mem_Ioo] at htanmem_y
    unfold chapter9XLogAbsTan
    have hy0 : y ≠ 0 := ne_of_gt (Set.mem_Ioo.mp hymem).1
    simp only [hy0, ite_false, abs_of_pos htanmem_y.1]
  have htan : HasDerivAt Real.tan (1 / Real.cos x ^ 2) x :=
    Real.hasDerivAt_tan (ne_of_gt hcos)
  have hlogtan : HasDerivAt (fun y : ℝ => Real.log (Real.tan y))
      ((Real.tan x)⁻¹ * (1 / Real.cos x ^ 2)) x :=
    (Real.hasDerivAt_log htan0).comp x htan
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  have hprod := hid.mul hlogtan
  have hsimp : 1 * Real.log (Real.tan x)
        + x * ((Real.tan x)⁻¹ * (1 / Real.cos x ^ 2))
      = Real.log (Real.tan x) + x / (Real.sin x * Real.cos x) := by
    have htan_eq : Real.tan x = Real.sin x / Real.cos x :=
      Real.tan_eq_sin_div_cos x
    rw [htan_eq]
    field_simp
  rw [hsimp] at hprod
  exact hprod.congr_of_eventuallyEq hEq

private def entry17K (x : ℝ) : ℝ :=
  entry17Ti2 (Real.tan x) - chapter9XLogAbsTan x

private lemma entry17_K_continuousOn :
    ContinuousOn entry17K (Set.Icc 0 (Real.pi / 4)) :=
  entry17_L_continuousOn.sub entry17_X_continuousOn

private lemma entry17_K_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    HasDerivAt entry17K (-Real.log (Real.tan x)) x := by
  have h := (entry17_L_hasDerivAt hx).sub (entry17_X_hasDerivAt hx)
  have hsimp : x / (Real.sin x * Real.cos x)
        - (Real.log (Real.tan x) + x / (Real.sin x * Real.cos x))
      = -Real.log (Real.tan x) := by ring
  rw [hsimp] at h
  exact h

private lemma entry17_K_zero : entry17K 0 = 0 := by
  have hX : chapter9XLogAbsTan 0 = 0 := by
    unfold chapter9XLogAbsTan
    simp
  unfold entry17K
  rw [entry17_L_zero, hX, sub_zero]

private lemma entry17_left_odd (x : ℝ) (k : ℕ) :
    Entry32Lambertdivisor.chapter9Entry19TanTerm (-x) k = -Entry32Lambertdivisor.chapter9Entry19TanTerm x k := by
  unfold Entry32Lambertdivisor.chapter9Entry19TanTerm
  rw [Real.tan_neg]
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [hodd.neg_pow, mul_neg, neg_div]

private lemma entry17_right_odd (x : ℝ) (k : ℕ) :
    Entry21Piseries2.chapter9Entry21SineTerm (-x) k = -Entry21Piseries2.chapter9Entry21SineTerm x k := by
  unfold Entry21Piseries2.chapter9Entry21SineTerm
  have harg : ((((4 * k + 2 : ℕ)) : ℝ)) * (-x) =
      -((((4 * k + 2 : ℕ)) : ℝ) * x) := by ring
  rw [harg, Real.sin_neg, neg_div]

private lemma entry17_X_odd (x : ℝ) :
    chapter9XLogAbsTan (-x) = -chapter9XLogAbsTan x := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [neg_zero, chapter9XLogAbsTan, ite_true, neg_zero]
  · have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
    unfold chapter9XLogAbsTan
    simp only [hnx0, hx0, ite_false]
    rw [Real.tan_neg, abs_neg]
    ring

private lemma entry17_tsum_left_odd (x : ℝ) :
    (∑' k : ℕ, Entry32Lambertdivisor.chapter9Entry19TanTerm (-x) k) =
      -(∑' k : ℕ, Entry32Lambertdivisor.chapter9Entry19TanTerm x k) := by
  have h : (fun k : ℕ => Entry32Lambertdivisor.chapter9Entry19TanTerm (-x) k) =
      (fun k : ℕ => -Entry32Lambertdivisor.chapter9Entry19TanTerm x k) :=
    funext (fun k => entry17_left_odd x k)
  rw [h, tsum_neg]

private lemma entry17_tsum_right_odd (x : ℝ) :
    (∑' k : ℕ, Entry21Piseries2.chapter9Entry21SineTerm (-x) k) =
      -(∑' k : ℕ, Entry21Piseries2.chapter9Entry21SineTerm x k) := by
  have h : (fun k : ℕ => Entry21Piseries2.chapter9Entry21SineTerm (-x) k) =
      (fun k : ℕ => -Entry21Piseries2.chapter9Entry21SineTerm x k) :=
    funext (fun k => entry17_right_odd x k)
  rw [h, tsum_neg]

private lemma entry17_S_eq_integral {x : ℝ}
    (hx : x ∈ Set.Icc 0 (Real.pi / 4)) :
    (∑' k : ℕ, Entry21Piseries2.chapter9Entry21SineTerm x k) =
      ∫ t in (0 : ℝ)..x, -Real.log (Real.tan t) := by
  rw [← tsum_sin_two_mul_odd_div_sq hx]
  apply tsum_congr
  intro k
  unfold Entry21Piseries2.chapter9Entry21SineTerm
  rw [show ((4 * k + 2 : ℕ) : ℝ) = 2 * ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring]

private lemma entry17_K_eq_integral {x : ℝ}
    (hx : x ∈ Set.Icc 0 (Real.pi / 4)) :
    entry17K x = ∫ t in (0 : ℝ)..x, -Real.log (Real.tan t) := by
  rw [Set.mem_Icc] at hx
  have hcont : ContinuousOn entry17K (Set.Icc 0 x) := by
    apply entry17_K_continuousOn.mono
    exact Set.Icc_subset_Icc le_rfl hx.2
  have hderiv : ∀ t ∈ Set.Ioo 0 x,
      HasDerivAt entry17K (-Real.log (Real.tan t)) t := by
    intro t ht
    have ht' : t ∈ Set.Ioo 0 (Real.pi / 4) :=
      Set.Ioo_subset_Ioo le_rfl hx.2 ht
    exact entry17_K_hasDerivAt ht'
  have hint : IntervalIntegrable (fun t : ℝ => -Real.log (Real.tan t))
      volume 0 x :=
    (intervalIntegrable_log_tan 0 x).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hcont
    hderiv hint
  rw [entry17_K_zero, sub_zero] at hFTC
  exact hFTC.symm

private lemma entry17_eq_of_nonneg {x : ℝ}
    (hx : x ∈ Set.Icc 0 (Real.pi / 4)) :
    (∑' k : ℕ, Entry32Lambertdivisor.chapter9Entry19TanTerm x k) =
      chapter9XLogAbsTan x + ∑' k : ℕ, Entry21Piseries2.chapter9Entry21SineTerm x k := by
  have hS := entry17_S_eq_integral hx
  have hK := entry17_K_eq_integral hx
  have hKS : entry17K x = ∑' k : ℕ, Entry21Piseries2.chapter9Entry21SineTerm x k := by
    rw [hK, hS]
  unfold entry17K at hKS
  have hL := entry17_left_eq_Ti2 x
  rw [hL]
  linarith [hKS]

/-- **The inverse tangent integral at $\tan x$.** Let $x$ be a real number with
$|x| \le \pi/4$, and let $P(x) = x \log|\tan x|$ for $x \ne 0$ and $P(0) = 0$. Then
$\cos x \ne 0$, the series
$T(x) = \sum_{k=0}^{\infty} (-1)^k \frac{\tan^{2k+1} x}{(2k+1)^2}$ (the inverse tangent integral
of $\tan x$) and $F(x) = \sum_{j=0}^{\infty} \frac{\sin((4j+2)x)}{(2j+1)^2}$ are both summable,
and $T(x) = P(x) + F(x)$.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 9.
-/
theorem ramanujan_part1_ch9_entry17_sec (x : ℝ) (hx : |x| ≤ Real.pi / 4) :
    Real.cos x ≠ 0 ∧
      Summable (Entry32Lambertdivisor.chapter9Entry19TanTerm x) ∧
      Summable (Entry21Piseries2.chapter9Entry21SineTerm x) ∧
      (∑' k : ℕ, Entry32Lambertdivisor.chapter9Entry19TanTerm x k) =
        chapter9XLogAbsTan x +
          ∑' k : ℕ, Entry21Piseries2.chapter9Entry21SineTerm x k := by
  have h21 := Entry21Piseries2.ramanujan_part1_ch9_entry21_piseries2 x hx
  have h32 := Entry32Lambertdivisor.ramanujan_part1_ch9_entry32_lambertdivisor x hx
  have hSleft : Summable (Entry32Lambertdivisor.chapter9Entry19TanTerm x) := by
    exact h32.2.2.1
  have hSright : Summable (Entry21Piseries2.chapter9Entry21SineTerm x) := by
    exact h21.2.2.1
  refine ⟨entry17_cos_ne_zero x hx, hSleft, hSright, ?_⟩
  rcases le_total 0 x with hxnn | hxnn
  · have hxIcc : x ∈ Set.Icc 0 (Real.pi / 4) := ⟨hxnn, le_of_abs_le hx⟩
    exact entry17_eq_of_nonneg hxIcc
  · have hxpos : 0 ≤ -x := neg_nonneg.mpr hxnn
    have habs_neg : |-x| ≤ Real.pi / 4 := by rwa [abs_neg]
    have hxIcc : -x ∈ Set.Icc 0 (Real.pi / 4) :=
      ⟨hxpos, le_of_abs_le habs_neg⟩
    have hpos := entry17_eq_of_nonneg hxIcc
    rw [entry17_tsum_left_odd, entry17_X_odd,
      entry17_tsum_right_odd] at hpos
    have hneg : -(∑' k : ℕ, Entry32Lambertdivisor.chapter9Entry19TanTerm x k) =
        -((chapter9XLogAbsTan x) +
          ∑' k : ℕ, Entry21Piseries2.chapter9Entry21SineTerm x k) := by
      rw [hpos]
      ring
    exact neg_injective hneg

end
end Entry17Sec
end MathlibExt.Analysis.Ramanujan.Part1Ch9
end
