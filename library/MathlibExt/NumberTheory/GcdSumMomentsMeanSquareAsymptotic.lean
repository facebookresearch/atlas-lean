/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.ArithmeticFunction.GcdSumMeanSquare
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.PerronKernel
import MathlibExt.Analysis.SpecialFunctions.Gamma.StripUpperBound
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.DirichletPolynomial.MeanSquare
import MathlibExt.NumberTheory.GcdSumMomentsExistsRiemannZetaNormLeExpLoglogSq
import MathlibExt.NumberTheory.LSeries.RiemannZetaGrowthBounds
import MathlibExt.NumberTheory.LSeries.RiemannZetaLogDeriv

/-!
# Second moment of the mean gcd-sum function

We shift a truncated Perron integral to the right of the critical line by the reciprocal
of a logarithm. Reflection in a vertical line transports a fourth moment estimate to this
moving line. Integration by parts on the contour lowers the pole order one step at a time.
-/

noncomputable section

namespace MetaMathlibExt
namespace MeanSquareContour

/-! ## Approximation of `ζ²` by a Dirichlet polynomial

The divisor coefficients control the mean square on the critical line. On the line of real
part `3/2`, sum the mean-square estimates for the successive dyadic blocks of the tail.
-/

namespace CriticalMean

open Finset MeasureTheory Complex
open scoped ComplexConjugate

open Filter Topology

private def coeff (n : ℕ) : ℂ := n.divisors.card

private def block (a b : ℕ) (s : ℂ) := ∑ n ∈ Ioc a b, LSeries.term coeff s n

private lemma block_diff (a b : ℕ) : Differentiable ℂ (block a b) := by
  unfold block
  refine Differentiable.fun_sum fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Ioc.mp hn).1; omega)
  simp only [LSeries.term_def₀ (show coeff 0 = 0 by simp [coeff]), cpow_def_of_ne_zero hn0]
  fun_prop

private lemma divisor_sq {s : ℂ} (h : 1 < s.re) :
    HasSum (LSeries.term coeff s) (riemannZeta s ^ 2) := by
  have he : LSeries.convolution (1 : ℕ → ℂ) 1 = coeff := by
    rw [LSeries.convolution_def]
    funext n
    simp only [Pi.one_apply]
    rw [Nat.sum_divisorsAntidiagonal (n := n) (fun _ _ => (1 : ℂ) * 1)]
    simp [coeff]
  rw [sq, ← he]
  exact (LSeriesHasSum_one h).convolution (LSeriesHasSum_one h)

private lemma energy {a b : ℕ} {x D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ n ∈ Ioc a b, (n : ℝ) ≤ D * (n : ℝ) ^ (x * 2)) :
    ∑ n ∈ Ioc a b, ‖LSeries.term coeff x n‖ ^ 2 ≤ D * (1 + Real.log b) ^ 4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (DirichletPolynomial.sum_divisor_pow_div_le 2 b) hD)
  rw [Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Ioc a b)
    (by intro n hn; simp only [mem_Ioc, mem_Icc] at hn ⊢; omega) (by intros; positivity))
  refine sum_le_sum fun n hn => ?_
  have hn' : 0 < n := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  rw [LSeries.norm_term_eq, ite_eq_right hn'.ne', ofReal_re, coeff, Complex.norm_natCast,
    div_pow, ← Real.rpow_mul_natCast hn0.le, Nat.cast_ofNat, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) hn0]
  exact (mul_le_mul_of_nonneg_left (hd n hn) (sq_nonneg (n.divisors.card : ℝ))).trans_eq
    (by ring)

private lemma block_mean {a b : ℕ} (hb : 0 < b) {x D U : ℝ} (hD : 0 ≤ D)
    (hd : ∀ n ∈ Ioc a b, (n : ℝ) ≤ D * (n : ℝ) ^ (x * 2))
    (hU : 0 ≤ U) (hu : U ≤ 3 * b) :
    (∫ t in (0 : ℝ)..U, ‖block a b (x + t * I)‖ ^ 2) ≤
      7 * b * (D * (1 + Real.log b) ^ 5) := by
  let c : ℕ → ℂ := fun n => if a < n then LSeries.term coeff x n else 0
  have hl (t : ℝ) : block a b (x + t * I) = DirichletPolynomial.value b c t := by
    have he : (Icc 1 b).filter (a < ·) = Ioc a b := by ext; simp; omega
    unfold block DirichletPolynomial.value c
    simp only [ite_mul, zero_mul, ← sum_filter, he]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1).ne'
    simp only [LSeries.term_def₀ (show coeff 0 = 0 by simp [coeff]), cpow_def_of_ne_zero hn0,
      ofReal_log (Nat.cast_nonneg _), ofReal_natCast]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have he : ∑ n ∈ Icc 1 b, ‖c n‖ ^ 2 ≤ D * (1 + Real.log b) ^ 4 := by
    have hs : (Icc 1 b).filter (a < ·) = Ioc a b := by ext; simp; omega
    simp only [c, apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
      ← sum_filter, hs]
    exact energy hD hd
  simp_rw [hl]
  refine (DirichletPolynomial.integral_norm_sq_le b c hU).trans ?_
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hL := Real.log_natCast_nonneg b
  calc
    _ ≤ (7 * b * (1 + Real.log b)) * (D * (1 + Real.log b) ^ 4) := by
      apply mul_le_mul _ he (by positivity) (by positivity)
      nlinarith
    _ = _ := by ring

private lemma block_sup (b : ℕ) (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖block 0 b s‖ ^ 2 ≤ b * (1 + Real.log b) ^ 5 := by
  have he := energy (a := 0) (b := b) (x := s.re) (D := 1) zero_le_one (by
    intro n hn
    rw [one_mul]
    exact Real.self_le_rpow_of_one_le (by exact_mod_cast (mem_Ioc.mp hn).1) (by linarith))
  have hc := sum_mul_sq_le_sq_mul_sq (Ioc 0 b) (fun _ => (1 : ℝ))
    (fun n => ‖LSeries.term coeff s n‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, Nat.card_Ioc, tsub_zero, mul_one] at hc
  have hL := Real.log_natCast_nonneg b
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hc.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + Real.log b) (by decide : 4 ≤ 5))
  simpa only [LSeries.norm_term_eq, ofReal_re, one_mul] using he

private lemma log_step {M : ℕ} (hM : 0 < M) (hL : 20 ≤ 1 + Real.log M) :
    (1 + Real.log (↑(2 * M : ℕ))) ^ 5 ≤ 4 / 3 * (1 + Real.log M) ^ 5 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  push_cast
  rw [Real.log_mul (by norm_num) hm.ne']
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have ha := Real.log_nonneg (show 1 ≤ (M : ℝ) by exact_mod_cast hM)
  calc
    _ ≤ (21 / 20 * (1 + Real.log M)) ^ 5 := by
      gcongr
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    _ ≤ _ := by rw [mul_pow]; gcongr; norm_num

private def vline (t : ℝ) : ℂ := 3 / 2 + t * I

private lemma block_int (a b : ℕ) (U : ℝ) :
    IntervalIntegrable (fun t => ‖block a b (vline t)‖ ^ 2) volume 0 U := by
  have := (block_diff a b).continuous
  apply Continuous.intervalIntegrable
  unfold vline
  fun_prop

private lemma shell {M : ℕ} (hM : 0 < M) (hL : 20 ≤ 1 + Real.log M)
    {U : ℝ} (hU : 0 ≤ U) (hu : U ≤ 3 * M) :
    (∫ t in (0 : ℝ)..U, ‖block M (2 * M) (vline t)‖ ^ 2) ≤
      3 * 7 * (1 + Real.log M) ^ 5 / M := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hd (n : ℕ) (hn : n ∈ Ioc M (2 * M)) :
      (n : ℝ) ≤ 1 / (M : ℝ) ^ 2 * (n : ℝ) ^ ((3 / 2 : ℝ) * 2) := by
    have hmn : (M : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
    rw [show (3 / 2 : ℝ) * 2 = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul, pow_succ (n : ℝ) 2,
      mul_comm (n : ℝ)]
    gcongr
  have h := block_mean (by omega : 0 < 2 * M) (by positivity) hd hU (by push_cast; linarith)
  have hs := log_step hM hL
  push_cast at h hs
  refine h.trans ?_
  calc
    _ ≤ 7 * (2 * M) * (1 / (M : ℝ) ^ 2 * (4 / 3 * (1 + Real.log M) ^ 5)) := by gcongr
    _ = (8 / 3) * 7 * (1 + Real.log M) ^ 5 / M := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

-- The next shell costs at most two thirds of the current bound. In the squared
-- triangle inequality the factor 6/5 on the remaining tail preserves this saving.
private lemma finite_tail (J : ℕ) {U : ℝ} (hU : 0 ≤ U) {M : ℕ}
    (hM : 0 < M) (hL : 20 ≤ 1 + Real.log M) (hu : U ≤ 3 * M) :
    (∫ t in (0 : ℝ)..U, ‖block M (2 ^ J * M) (vline t)‖ ^ 2) ≤
      90 * 7 * (1 + Real.log M) ^ 5 / M := by
  induction J generalizing M with
  | zero =>
    simpa [block] using (show (0 : ℝ) ≤ 90 * 7 * (1 + Real.log M) ^ 5 / M by positivity)
  | succ J ih =>
    have hm : 0 < (M : ℝ) := by exact_mod_cast hM
    have h2 : (M : ℝ) ≤ ↑(2 * M : ℕ) := by push_cast; linarith
    have h := ih (M := 2 * M) (by omega) (by linarith [Real.log_le_log hm h2]) (by linarith)
    have hs := log_step hM hL
    have hh : (∫ t in (0 : ℝ)..U, ‖block (2 * M) (2 ^ J * (2 * M)) (vline t)‖ ^ 2) ≤
        60 * 7 * (1 + Real.log M) ^ 5 / M := by
      refine h.trans ?_
      calc
        _ ≤ 90 * 7 * (4 / 3 * (1 + Real.log M) ^ 5) / ↑(2 * M : ℕ) := by gcongr
        _ = _ := by push_cast; field_simp; ring
    rw [pow_succ, mul_assoc]
    let k := 2 ^ J * (2 * M)
    have hk : 2 * M ≤ k := Nat.le_mul_of_pos_left _ (by positivity)
    have he (t : ℝ) : block M k (vline t) =
        block M (2 * M) (vline t) + block (2 * M) k (vline t) :=
      (sum_Ioc_consecutive _ (by omega) hk).symm
    have hp (z w : ℂ) : ‖z + w‖ ^ 2 ≤ 6 * ‖z‖ ^ 2 + (6 / 5) * ‖w‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
      nlinarith [sq_nonneg (5 * ‖z‖ - ‖w‖)]
    have hi := (block_int M (2 * M) U).const_mul 6
    have hj := (block_int (2 * M) k U).const_mul (6 / 5)
    refine le_trans (intervalIntegral.integral_mono_on hU (block_int M k U) (hi.add hj)
      (fun t _ => by rw [he]; exact hp _ _)) ?_
    rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (shell hM hL hU hu) (by norm_num : (0 : ℝ) ≤ 6))
      (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 6 / 5))).trans_eq (by ring)

private lemma tail {M : ℕ} (hM : 0 < M) (hL : 20 ≤ 1 + Real.log M) :
    (∫ t in (0 : ℝ)..2 * M, ‖riemannZeta (vline t) ^ 2 - block 0 M (vline t)‖ ^ 2) ≤
      90 * 7 * (1 + Real.log M) ^ 5 / M := by
  let g (n : ℕ) := ‖LSeries.term coeff (3 / 2) n‖
  have hg : Summable g := (divisor_sq (s := 3 / 2) (by norm_num)).summable.norm
  let F (J : ℕ) (t : ℝ) := ‖block M (2 ^ J * M) (vline t)‖ ^ 2
  have hlim (t : ℝ) : Tendsto (fun J => F J t) atTop
      (𝓝 (‖riemannZeta (vline t) ^ 2 - block 0 M (vline t)‖ ^ 2)) := by
    have ht : Tendsto (fun J : ℕ => 2 ^ J * M + 1) atTop atTop :=
      tendsto_atTop_mono (fun J => (Nat.le_mul_of_pos_right (2 ^ J) hM).trans
        (Nat.le_succ _)) (tendsto_pow_atTop_atTop_of_one_lt (by decide))
    have h := (divisor_sq (s := vline t) (by norm_num [vline])).tendsto_sum_nat.comp ht
    apply ((h.sub_const (block 0 M (vline t))).norm.pow 2).congr'
    filter_upwards with J
    have hJ : M ≤ 2 ^ J * M := Nat.le_mul_of_pos_left _ (by positivity)
    dsimp [Function.comp_def, F, block]
    rw [Nat.range_succ_eq_Icc_zero, ← insert_left_Ioc (Nat.zero_le _),
      sum_insert left_notMem_Ioc, LSeries.term_zero, zero_add,
      ← sum_Ioc_consecutive _ (Nat.zero_le M) hJ, add_sub_cancel_left]
  have hc (J : ℕ) : Continuous (F J) := by
    have := (block_diff M (2 ^ J * M)).continuous
    unfold F vline; fun_prop
  have hb (J : ℕ) (t : ℝ) : ‖F J t‖ ≤ (∑' n, g n) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F J t by unfold F; positivity)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    have he (n : ℕ) : ‖LSeries.term coeff (vline t) n‖ = g n := by
      simp [g, LSeries.norm_term_eq, vline]
    simp_rw [he]
    exact hg.sum_le_tsum _ fun _ _ => norm_nonneg _
  refine le_of_tendsto (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := F) (l := atTop) (fun _ => (∑' n, g n) ^ 2)
    (.of_forall fun J => (hc J).aestronglyMeasurable)
    (.of_forall fun J => .of_forall fun t _ => hb J t) intervalIntegrable_const
    (.of_forall fun t _ => hlim t)) ?_
  exact .of_forall fun J => finite_tail J (by positivity) hM hL
    (by linarith [Nat.cast_nonneg (α := ℝ) M])

/-- A single entire function approximates the square of zeta in mean on the right
edge and has controlled energy on the critical line. -/
private theorem exists_approximation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → 20 ≤ 1 + Real.log N →
      ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
        (∀ s : ℂ, 1 / 2 ≤ s.re → ‖P s‖ ^ 2 ≤ N * (1 + Real.log N) ^ 5) ∧
        (∫ t in (0 : ℝ)..2 * N, ‖P (1 / 2 + t * I)‖ ^ 2) ≤ C * N * (1 + Real.log N) ^ 5 ∧
        (∫ t in (0 : ℝ)..2 * N, ‖riemannZeta (3 / 2 + t * I) ^ 2 - P (3 / 2 + t * I)‖ ^ 2) ≤
          C * (1 + Real.log N) ^ 5 / N := by
  refine ⟨90 * 7, by positivity, fun N hn hl =>
    ⟨block 0 N, block_diff _ _, block_sup N, ?_, tail hn hl⟩⟩
  have hd (n : ℕ) (_ : n ∈ Ioc 0 N) : (n : ℝ) ≤ 1 * (n : ℝ) ^ ((1 / 2 : ℝ) * 2) := by
    norm_num
  have h := block_mean hn zero_le_one hd (U := 2 * N) (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) N])
  push_cast at h
  rw [one_mul] at h
  exact h.trans (by gcongr; linarith)

end CriticalMean

/-! ## The fourth moment on the critical line

Multiply the error in approximating `ζ²` by its phase factor and shift the square,
not the absolute square. On the critical line the main term after the rotation is
real, so the real part of the square suffices for a lower bound.
-/

namespace CriticalMean

open Complex MeasureTheory Set
open scoped ComplexConjugate

private def R (s : ℂ) := Gammaℝ s / Gammaℝ (1 - s)

private lemma gamma_ne {s : ℂ} (h : s.im ≠ 0) : Gammaℝ s ≠ 0 := by
  rw [Ne, Gammaℝ_eq_zero_iff]
  rintro ⟨n, rfl⟩
  simp at h

private lemma diff_R {s : ℂ} (h : s.im ≠ 0) : DifferentiableAt ℂ R s := by
  have h1 : DifferentiableAt ℂ Gammaℝ s := by
    have hi : DifferentiableAt ℂ (Gammaℝ⁻¹)⁻¹ s :=
      (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (gamma_ne h))
    simpa only [inv_inv] using hi
  unfold R
  simp only [div_eq_mul_inv]
  exact h1.mul ((differentiable_Gammaℝ_inv (1 - s)).comp s
    (differentiableAt_const _ |>.sub differentiableAt_id))

private lemma critical {s : ℂ} (hs : s.re = 1 / 2) (hi : 0 < s.im) :
    ‖R s‖ = 1 ∧ R s * riemannZeta s ^ 2 = (↑(‖riemannZeta s‖ ^ 2) : ℂ) := by
  have he : 1 - s = conj s := by apply Complex.ext <;> norm_num [hs]
  have hn := gamma_ne hi.ne'
  have hn0 : s ≠ 0 := by intro h; simp [h] at hi
  have hn1 : 1 - s ≠ 0 := by rw [he]; simpa using hn0
  constructor
  · rw [R, he, Gammaℝ_conj, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hn)]
  have hz : R s * riemannZeta s = conj (riemannZeta s) := by
    rw [← riemannZeta_conj, ← he, riemannZeta_def_of_ne_zero hn0,
      riemannZeta_def_of_ne_zero hn1, completedRiemannZeta_one_sub, R]
    rw [div_mul_div_comm, mul_comm (Gammaℝ s), mul_div_mul_right _ _ hn]
  rw [← normSq_eq_norm_sq, ← mul_conj, sq, ← mul_assoc, hz, mul_comm]

private lemma right {s : ℂ} (hs : s.re = 3 / 2) (hi : 1 ≤ s.im) : ‖R s‖ ≤ 2 * s.im := by
  have he : 1 - s + 2 = conj s := by apply Complex.ext <;> simp only [sub_re, sub_im,
    one_re, one_im, conj_re, conj_im, add_re, add_im, re_ofNat, im_ofNat, hs] <;> norm_num
  have hn : (1 - s).im ≠ 0 := by simp; linarith
  have hn0 : 1 - s ≠ 0 := by intro h; simp [h] at hn
  have hh := congrArg (fun z : ℂ => ‖z‖) (Gammaℝ_add_two hn0)
  simp only [he, Gammaℝ_conj, norm_conj, norm_div, norm_mul, Complex.norm_two,
    Complex.norm_of_nonneg Real.pi_pos.le] at hh
  have hπ := Real.pi_gt_three
  have hg := norm_pos_iff.mpr (gamma_ne hn)
  have hss : ‖1 - s‖ ≤ 2 * s.im := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg, hs,
      abs_of_pos (show 0 < s.im by linarith)]
    norm_num; linarith
  rw [R, norm_div, hh, div_right_comm, div_right_comm _ 2, mul_div_cancel_left₀ _ hg.ne']
  exact (div_le_self (by positivity) (by linarith : 1 ≤ Real.pi)).trans
    ((div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans hss)

private lemma cos_bound (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_exp, mul_I_re, neg_im, neg_neg]
  linarith [Real.exp_le_exp.mpr (neg_le_abs z.im), Real.exp_le_exp.mpr (le_abs_self z.im)]

private lemma growth : ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 →
    1 ≤ s.im → ‖R s‖ ≤ C * s.im ^ k ∧ ‖riemannZeta s‖ ≤ C * s.im ^ k := by
  obtain ⟨C, A, hC, hA, hg⟩ := exists_norm_Gamma_le_mul_rpow_mul_exp (1 / 2) (3 / 2) le_rfl
  obtain ⟨D, B, hD, hB, hz⟩ := exists_norm_riemannZeta_le_rpow (σ₀ := 1 / 2) (by norm_num)
    (3 / 2)
  let k := ⌈A + B⌉₊
  have hk : A + B ≤ k := Nat.le_ceil _
  refine ⟨2 * C + D, by positivity, k, fun s h0 h1 ht => ?_⟩
  have ht0 : 0 < s.im := by linarith
  have hh := hg s h0 h1 (by rwa [abs_of_pos ht0])
  have hd := hz s h0 h1 (by rwa [abs_of_pos ht0])
  rw [abs_of_pos ht0] at hh hd
  have hr (x : ℝ) (hx : x ≤ k) : s.im ^ x ≤ s.im ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht hx
  constructor
  · have hex (n : ℕ) : s ≠ -(2 * n + 1) := by intro he; norm_num [he] at ht
    have hc := cos_bound (↑Real.pi * s / 2)
    rw [show (↑Real.pi * s / 2 : ℂ).im = Real.pi / 2 * s.im by simp; ring,
      abs_of_pos (by positivity)] at hc
    have hp : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ ≤ 1 := by
      rw [← ofReal_ofNat (n := 2), ← ofReal_mul, norm_cpow_eq_rpow_re_of_pos (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
        (by rw [neg_re]; linarith)
    rw [R, Gammaℝ_div_Gammaℝ_one_sub hex, Gammaℂ_def, norm_mul, norm_mul, norm_mul,
      Complex.norm_two]
    calc
      _ ≤ 2 * 1 * (C * s.im ^ A * Real.exp (-(Real.pi / 2) * s.im)) *
          Real.exp (Real.pi / 2 * s.im) := by gcongr
      _ = 2 * C * s.im ^ A := by
        rw [mul_assoc, mul_assoc (C * _), ← Real.exp_add, neg_mul, neg_add_cancel,
          Real.exp_zero]; ring
      _ ≤ _ := mul_le_mul (by linarith) (hr A (by linarith)) (by positivity) (by positivity)
  · exact hd.trans (mul_le_mul (by linarith) (hr B (by linarith)) (by positivity) (by positivity))

-- The weight is real and nonnegative on the left, at least one up to height N,
-- and at most 1/N in modulus along the top.
private def W (N : ℝ) (s : ℂ) := 2 + I * (s - 1 / 2) / N

private def integrand (N : ℝ) (m : ℕ) (P : ℂ → ℂ) (s : ℂ) :=
  (R s * (riemannZeta s ^ 2 - P s)) ^ 2 * W N s ^ m

private lemma diff_integrand {N : ℝ} {m : ℕ} {P : ℂ → ℂ} (hp : Differentiable ℂ P)
    {s : ℂ} (hs : 0 < s.im) : DifferentiableAt ℂ (integrand N m P) s := by
  have hz := differentiableAt_riemannZeta (s := s) (by intro h; simp [h] at hs)
  have hr := diff_R hs.ne'
  unfold integrand W
  fun_prop

private lemma weight {N x t : ℝ} (hN : 1 ≤ N) (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (ht : t ∈ Icc (0 : ℝ) (2 * N)) : ‖W N (x + t * I)‖ ≤ 3 := by
  have hn : 0 < N := by linarith
  have hw : W N (x + t * I) = ↑(2 - t / N) + ↑((x - 1 / 2) / N) * I := by
    unfold W
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [hw]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one,
    Complex.norm_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hn).mpr ht.2)),
    Complex.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hn.le)]
  linarith [div_nonneg ht.1 hn.le,
    (div_le_iff₀ hn).mpr (by linarith [hx.2] : x - 1 / 2 ≤ 1 * N)]

private lemma weight_top {N x : ℝ} (hn : 0 < N) (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    ‖W N (x + ↑(2 * N) * I)‖ ≤ 1 / N := by
  have hw : W N (x + ↑(2 * N) * I) = ↑(x - 1 / 2) * I / (N : ℂ) := by
    unfold W
    push_cast
    have : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [hw, norm_div, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg hn.le,
    Complex.norm_of_nonneg (sub_nonneg.mpr hx.1)]
  exact div_le_div_of_nonneg_right (by linarith [hx.2]) hn.le

private lemma horizontal : ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ,
    ∀ (N E : ℝ) (P : ℂ → ℂ), 10 ≤ N → 1 ≤ E → (∀ s : ℂ, 1 / 2 ≤ s.re → ‖P s‖ ^ 2 ≤ E) →
    ∀ t : ℝ, t = 10 ∨ t = 2 * N →
      ‖∫ x in (1 / 2 : ℝ)..3 / 2, integrand N m P (x + t * I)‖ ≤ C * E := by
  obtain ⟨C, hc, k, h⟩ := growth
  let m := k * 6
  refine ⟨C ^ 2 * (2 * C ^ 4 + 2) * 30 ^ m, by positivity, m, fun N E P hN hE hp t ht => ?_⟩
  have hn : 0 < N := by linarith
  have he : 0 ≤ E := by linarith
  have ht1 : 1 ≤ t := by rcases ht with rfl | rfl <;> linarith
  have ht0 : 0 < t := by linarith
  suffices ∀ x ∈ uIoc (1 / 2 : ℝ) (3 / 2), ‖integrand N m P (x + t * I)‖ ≤
      C ^ 2 * (2 * C ^ 4 + 2) * 30 ^ m * E by
    simpa only [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const this
  intro x hx
  rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)] at hx
  have hxx := Ioc_subset_Icc_self hx
  let s : ℂ := x + t * I
  have hs : s.re = x := by simp [s]
  have hi : s.im = t := by simp [s]
  have h0 : 1 / 2 ≤ s.re := hs.symm ▸ hxx.1
  obtain ⟨hr, hz⟩ := h s h0 (by rw [hs]; exact hxx.2) (by rwa [hi])
  rw [hi] at hr hz
  have hw : t * ‖W N s‖ ≤ 30 := by
    rcases ht with rfl | rfl
    · linarith [weight (by linarith : 1 ≤ N) hxx (show (10 : ℝ) ∈ Icc 0 (2 * N) by
        constructor <;> linarith)]
    · refine (mul_le_mul_of_nonneg_left (weight_top hn hxx) (by positivity : 0 ≤ 2 * N)).trans ?_
      field_simp
      linarith
  have hsub : ‖riemannZeta s ^ 2 - P s‖ ^ 2 ≤ (2 * C ^ 4 + 2) * (t ^ k) ^ 4 * E := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (riemannZeta s ^ 2) (P s)) 2
    rw [norm_pow] at h1
    refine h1.trans ?_
    have ht4 : 1 ≤ (t ^ k) ^ 4 := one_le_pow₀ (one_le_pow₀ ht1)
    calc
      _ ≤ 2 * ‖riemannZeta s‖ ^ 4 + 2 * ‖P s‖ ^ 2 := by
        nlinarith [sq_nonneg (‖riemannZeta s‖ ^ 2 - ‖P s‖)]
      _ ≤ 2 * (C * t ^ k) ^ 4 + 2 * E := by gcongr; exact hp s h0
      _ ≤ _ := by
        rw [mul_pow]
        linarith only [le_mul_of_one_le_right (by positivity : 0 ≤ C ^ 4 * (t ^ k) ^ 4) hE,
          le_mul_of_one_le_left he ht4]
  change ‖integrand N m P s‖ ≤ _
  rw [integrand, norm_mul, norm_pow, norm_mul, mul_pow, norm_pow]
  calc
    _ ≤ (C * t ^ k) ^ 2 * ((2 * C ^ 4 + 2) * (t ^ k) ^ 4 * E) * ‖W N s‖ ^ m := by gcongr
    _ = C ^ 2 * (2 * C ^ 4 + 2) * (t * ‖W N s‖) ^ m * E := by
      rw [mul_pow t, show t ^ m = (t ^ k) ^ 6 from pow_mul _ _ _]; ring
    _ ≤ _ := by gcongr

private lemma rotation (a : ℝ) (z : ℂ) :
    a ^ 2 ≤ 2 * (((a : ℂ) - z) ^ 2).re + 2 * ‖z‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, sq ((a : ℂ) - z), mul_re, sub_re, sub_im,
    ofReal_re, ofReal_im]
  nlinarith [sq_nonneg (a - 2 * z.re)]

private lemma left_bound {N t : ℝ} (hN : 10 ≤ N) (m : ℕ) (P : ℂ → ℂ)
    (ht : t ∈ Icc 10 (2 * N)) :
    (2 - t / N) ^ m * ‖riemannZeta (1 / 2 + t * I)‖ ^ 4 ≤
      2 * (integrand N m P (1 / 2 + t * I)).re + 2 * 2 ^ m * ‖P (1 / 2 + t * I)‖ ^ 2 := by
  have hn : 0 < N := by linarith
  let s : ℂ := 1 / 2 + t * I
  have hw : W N s = ↑(2 - t / N) := by
    unfold W s
    rw [add_sub_cancel_left, mul_left_comm, I_mul_I]
    push_cast
    ring
  have ht0 : 0 < t := by linarith [ht.1]
  obtain ⟨hr, hz⟩ := critical (s := s) (by norm_num [s]) (by simpa [s] using ht0)
  have h := rotation (‖riemannZeta s‖ ^ 2) (R s * P s)
  rw [norm_mul, hr, one_mul, ← pow_mul] at h
  change (2 - t / N) ^ m * ‖riemannZeta s‖ ^ 4 ≤
    2 * (integrand N m P s).re + 2 * 2 ^ m * ‖P s‖ ^ 2
  rw [integrand, mul_sub, hz, hw, ← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have h0 : 0 ≤ 2 - t / N := sub_nonneg.mpr ((div_le_iff₀ hn).mpr ht.2)
  have h2 : (2 - t / N) ^ m ≤ 2 ^ m := pow_le_pow_left₀ h0 (by linarith [div_pos ht0 hn]) _
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg h0 m),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖P s‖)]

private lemma rect {N : ℝ} (hN : 10 ≤ N) (f : ℂ → ℂ)
    (hf : ∀ s : ℂ, 0 < s.im → DifferentiableAt ℂ f s) {A D : ℝ}
    (ha : ‖∫ x in (1 / 2 : ℝ)..3 / 2, f (x + (10 : ℝ) * I)‖ ≤ A)
    (hb : ‖∫ x in (1 / 2 : ℝ)..3 / 2, f (x + ↑(2 * N) * I)‖ ≤ A)
    (hd : ‖∫ t in (10 : ℝ)..2 * N, f (3 / 2 + t * I)‖ ≤ D) :
    (∫ t in (10 : ℝ)..2 * N, (f (1 / 2 + t * I)).re) ≤ 2 * A + D := by
  let z : ℂ := 1 / 2 + 10 * I
  let w : ℂ := 3 / 2 + ↑(2 * N) * I
  have hz : z.im = 10 := by norm_num [z]
  have hw : w.im = 2 * N := by simp [w]
  have ha' : z.re = 1 / 2 := by norm_num [z]
  have hb' : w.re = 3 / 2 := by norm_num [w]
  have ht : 10 ≤ 2 * N := by linarith
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f z w (by
    intro s hs
    have hi : s.im ∈ uIcc z.im w.im := hs.2
    rw [hz, hw, uIcc_of_le ht] at hi
    exact (hf s (by linarith [hi.1])).differentiableWithinAt)
  rw [hz, hw, ha', hb', sub_eq_zero] at h
  push_cast at h ha hb
  have hi : IntervalIntegrable (fun t : ℝ => f (1 / 2 + t * I)) volume 10 (2 * N) := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht fun t h => ?_
    exact ((hf _ (by simpa using (show 0 < t by linarith [h.1]))).continuousAt.comp
      (f := fun t : ℝ => 1 / 2 + t * I) (by fun_prop)).continuousWithinAt
  have e : (∫ t in (10 : ℝ)..2 * N, (f (1 / 2 + t * I)).re) =
      (∫ t in (10 : ℝ)..2 * N, f (1 / 2 + t * I)).re := reCLM.intervalIntegral_comp_comm hi
  rw [e]
  refine (re_le_norm _).trans ?_
  rw [← one_mul ‖∫ t in (10 : ℝ)..2 * N, f (1 / 2 + t * I)‖, ← norm_I, ← norm_smul, ← h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  · rwa [norm_smul, norm_I, one_mul]

private lemma right_bound {N L C : ℝ} (hN : 10 ≤ N) (m : ℕ) (P : ℂ → ℂ)
    (hp : Differentiable ℂ P)
    (ht : (∫ t in (0 : ℝ)..2 * N, ‖riemannZeta (3 / 2 + t * I) ^ 2 - P (3 / 2 + t * I)‖ ^ 2) ≤
      C * L / N) :
    ‖∫ t in (10 : ℝ)..2 * N, integrand N m P (3 / 2 + t * I)‖ ≤
      16 * 3 ^ m * C * (N * L) := by
  let g (t : ℝ) := ‖riemannZeta (3 / 2 + t * I) ^ 2 - P (3 / 2 + t * I)‖ ^ 2
  have hn : 0 < N := by linarith
  have hu : 10 ≤ 2 * N := by linarith
  have hg : Continuous g := by
    have hz : Continuous fun t : ℝ => riemannZeta (3 / 2 + t * I) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      exact (differentiableAt_riemannZeta (s := 3 / 2 + t * I) (by
        intro h; have := congrArg Complex.re h; norm_num at this)).continuousAt.comp
          (f := fun t : ℝ => 3 / 2 + t * I) (by fun_prop)
    have := hp.continuous
    unfold g
    fun_prop
  have hf : IntervalIntegrable (fun t : ℝ => ‖integrand N m P (3 / 2 + t * I)‖)
      volume 10 (2 * N) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hu fun t h => ?_
    have hi : 0 < (3 / 2 + t * I : ℂ).im := by simpa using (show 0 < t by linarith [h.1])
    exact (((diff_integrand (N := N) (m := m) hp hi).continuousAt.comp
      (f := fun t : ℝ => 3 / 2 + t * I) (by fun_prop)).norm).continuousWithinAt
  have hgi : (∫ t in (10 : ℝ)..2 * N, g t) ≤ C * L / N :=
    (intervalIntegral.integral_mono_interval (by norm_num) hu le_rfl
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hg.intervalIntegrable 0 _)).trans ht
  refine (intervalIntegral.norm_integral_le_integral_norm hu).trans ?_
  refine le_trans (intervalIntegral.integral_mono_on hu hf
    ((hg.intervalIntegrable 10 _).const_mul ((4 * N) ^ 2 * 3 ^ m)) ?_) ?_
  · intro t ht
    have hr := right (s := 3 / 2 + t * I) (by norm_num) (by simpa using
      (show 1 ≤ t by linarith [ht.1]))
    have hr' : ‖R (3 / 2 + t * I)‖ ≤ 4 * N := by
      rw [show (3 / 2 + t * I : ℂ).im = t by simp] at hr
      linarith [ht.2]
    have hw := weight (by linarith : 1 ≤ N) (show (3 / 2 : ℝ) ∈ Icc (1 / 2) (3 / 2) by
      constructor <;> norm_num) (show t ∈ Icc 0 (2 * N) from ⟨by linarith [ht.1], ht.2⟩)
    push_cast at hw
    unfold g integrand
    rw [norm_mul, norm_pow, norm_pow, norm_mul, mul_pow, mul_right_comm]
    gcongr
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hgi (by positivity : 0 ≤ (4 * N) ^ 2 * 3 ^ m)).trans_eq
      (by field_simp; ring)

private lemma critical_continuous : Continuous fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖ ^ 4 := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hn : 1 / 2 + t * I ≠ (1 : ℂ) := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact ((differentiableAt_riemannZeta hn).continuousAt.comp
    (f := fun t : ℝ => 1 / 2 + t * I) (by fun_prop)).norm.pow 4

private lemma left_integral {N : ℝ} (hN : 10 ≤ N) (m : ℕ) (P : ℂ → ℂ)
    (hp : Differentiable ℂ P) {A D : ℝ}
    (hA : (∫ t in (10 : ℝ)..2 * N, (integrand N m P (1 / 2 + t * I)).re) ≤ A)
    (hD : (∫ t in (0 : ℝ)..2 * N, ‖P (1 / 2 + t * I)‖ ^ 2) ≤ D) :
    (∫ t in (10 : ℝ)..N, ‖riemannZeta (1 / 2 + t * I)‖ ^ 4) ≤ 2 * A + 2 * 2 ^ m * D := by
  have hn : 0 < N := by linarith
  have hu : 10 ≤ 2 * N := by linarith
  let g (t : ℝ) := (2 - t / N) ^ m * ‖riemannZeta (1 / 2 + t * I)‖ ^ 4
  have hg : Continuous g := (by fun_prop : Continuous fun t : ℝ => (2 - t / N) ^ m).mul
    critical_continuous
  have hf : IntervalIntegrable (fun t : ℝ => (integrand N m P (1 / 2 + t * I)).re)
      volume 10 (2 * N) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hu fun t h => ?_
    have hi : 0 < (1 / 2 + t * I : ℂ).im := by simpa using (show 0 < t by linarith [h.1])
    have hcont := (diff_integrand (N := N) (m := m) hp hi).continuousAt
    exact (continuous_re.continuousAt.comp (hcont.comp
      (f := fun t : ℝ => 1 / 2 + t * I) (by fun_prop))).continuousWithinAt
  have hc : Continuous (fun t : ℝ => ‖P (1 / 2 + t * I)‖ ^ 2) := by
    have := hp.continuous
    fun_prop
  have hD' := (intervalIntegral.integral_mono_interval (by norm_num : (0 : ℝ) ≤ 10) hu le_rfl
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable 0 _)).trans hD
  calc
    _ ≤ ∫ t in (10 : ℝ)..N, g t := by
      refine intervalIntegral.integral_mono_on hN (critical_continuous.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _) fun t ht => le_mul_of_one_le_left (by positivity) ?_
      exact one_le_pow₀ (by linarith [div_le_one_of_le₀ ht.2 hn.le])
    _ ≤ ∫ t in (10 : ℝ)..2 * N, g t := by
      refine intervalIntegral.integral_mono_interval le_rfl hN (by linarith) ?_
        (hg.intervalIntegrable _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_iff₀ hn).mpr ht.2)) m) (by positivity)
    _ ≤ _ := by
      have ha := hf.const_mul 2
      have hb := (hc.intervalIntegrable 10 (2 * N) (μ := volume)).const_mul (2 * 2 ^ m)
      refine le_trans (intervalIntegral.integral_mono_on hu (hg.intervalIntegrable _ _)
        (ha.add hb) (fun t ht => left_bound hN m P ht)) ?_
      rw [intervalIntegral.integral_add ha hb, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
        (mul_le_mul_of_nonneg_left hD' (by positivity))

/-- The unweighted fourth moment on the critical line up to an integer endpoint. -/
private theorem critical_mean : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 10 ≤ (N : ℝ) → 20 ≤ 1 + Real.log N →
    (∫ t in (10 : ℝ)..N, ‖riemannZeta (1 / 2 + t * I)‖ ^ 4) ≤ C * N * (1 + Real.log N) ^ 5 := by
  obtain ⟨C, hC, h⟩ := exists_approximation
  obtain ⟨A, hA, m, hh⟩ := horizontal
  refine ⟨2 * (2 * A + 16 * 3 ^ m * C) + 2 * 2 ^ m * C, by positivity, fun N hn hl => ?_⟩
  obtain ⟨P, hp, hs, hc, ht⟩ := h N (by exact_mod_cast (show (0 : ℝ) < N by linarith)) hl
  have he : 1 ≤ N * (1 + Real.log N) ^ 5 := one_le_mul_of_one_le_of_one_le
    (by linarith) (one_le_pow₀ (by linarith))
  have hb := hh N _ P hn he hs
  have hf := rect hn (integrand N m P) (fun _ h => diff_integrand hp h)
    (hb 10 (.inl rfl)) (hb _ (.inr rfl)) (right_bound hn m P hp ht)
  exact (left_integral hn m P hp hf hc).trans_eq (by ring)

end CriticalMean

open Complex Filter MeasureTheory Set Asymptotics
open scoped ComplexConjugate Topology Interval

private lemma series_bound {s : ℂ} {f : ℕ → ℂ} {g : ℕ → ℝ}
    (hf : LSeriesSummable f s) (hg : LSeriesSummable (fun n => ↑(g n)) (s.re : ℂ))
    (h : ∀ n, ‖f n‖ ≤ g n) :
    ‖LSeries f s‖ ≤ ‖LSeries (fun n => ↑(g n)) (s.re : ℂ)‖ := by
  unfold LSeriesSummable at hf hg
  refine (norm_tsum_le_tsum_norm hf.norm).trans (le_trans ?_ (re_le_norm _))
  unfold LSeries
  rw [Complex.re_tsum hg]
  refine hf.norm.tsum_le_tsum (fun n => ?_) (reCLM.summable hg)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.norm_term_eq, ite_eq_right hn, LSeries.term_of_ne_zero hn,
    ← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg n), ← ofReal_div, ofReal_re]
  exact div_le_div_of_nonneg_right (h n) (by positivity)

private lemma bound_inv {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖⁻¹ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  have he := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at he
  rw [← norm_inv, (mul_eq_one_iff_inv_eq₀ (riemannZeta_ne_zero_of_one_le_re hs.le)).mp he,
    ← LSeries_one_eq_riemannZeta (s := s.re) hs]
  have h : (1 : ℕ → ℂ) = (fun _ => ↑(1 : ℝ)) := by ext; simp
  rw [h]
  refine series_bound (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
    (by rw [← h]; exact LSeriesSummable_one_iff.mpr hs) fun n => ?_
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

/-! ## The fourth moment with weight `1/t`

For a line of real part `r`, reflect the square of zeta in that line and multiply by
`i / (s - r)`. The product on the line is the real, nonnegative integrand `|ζ|⁴ / t`.
Shift to the nearer edge of the strip, then absorb half the largest weighted moment.
-/

private def line (r t : ℝ) : ℂ := r + t * I

private def fourth (r t : ℝ) := ‖riemannZeta (line r t)‖ ^ 4

private def moment (T r : ℝ) := ∫ t in (10 : ℝ)..T, fourth r t / t

private def good (x T : ℝ) : Prop := x ^ 6 ≤ T ∧ T ≤ 2 * x ^ 6 ∧
    ∀ r : ℝ, 1 / 2 ≤ r → fourth r T ≤ x

@[simp] private lemma line_re (r t : ℝ) : (line r t).re = r := by simp [line]
@[simp] private lemma line_im (r t : ℝ) : (line r t).im = t := by simp [line]

private lemma line_norm (r t : ℝ) : |t| ≤ ‖line r t‖ := by
  simpa using abs_im_le_norm (line r t)

private lemma fourth_nonneg (r t : ℝ) : 0 ≤ fourth r t := by unfold fourth; positivity

private lemma fourth_neg (r t : ℝ) : fourth r (-t) = fourth r t := by
  have he : line r (-t) = conj (line r t) := by apply Complex.ext <;> simp
  rw [fourth, he, riemannZeta_conj, norm_conj, fourth]

private lemma good.large {x T : ℝ} (h : good x T) (hx : 10 ≤ x) : x ≤ T :=
  (le_self_pow₀ (by linarith : 1 ≤ x) (by decide : 6 ≠ 0)).trans h.1

private lemma good_height : ∀ᶠ x : ℝ in atTop, ∃ T, good x T := by
  obtain ⟨C, U, h⟩ := exists_riemannZeta_norm_le_exp_loglog_sq
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).const_mul_left
    (24 * C)).def (by norm_num : (0 : ℝ) < 1)
  have hs := tendsto_pow_atTop (by decide : 6 ≠ 0) (α := ℝ)
  filter_upwards [hs.eventually (eventually_ge_atTop U), eventually_ge_atTop (10 : ℝ),
    (Real.tendsto_log_atTop.comp hs).eventually hsmall] with x hu hx he
  obtain ⟨T, ht, hz⟩ := h (x ^ 6) hu
  refine ⟨T, ht.1.le, ht.2.le, fun r hr => ?_⟩
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hl' : 0 < Real.log (x ^ 6) := by rw [Real.log_pow]; positivity
  change ‖24 * C * Real.log (Real.log (x ^ 6)) ^ (2 : ℝ)‖ ≤ 1 * ‖Real.log (x ^ 6) ^ (1 : ℝ)‖ at he
  rw [Real.rpow_two, Real.rpow_one, one_mul, Real.norm_of_nonneg hl'.le, Real.norm_eq_abs] at he
  have hh := (le_abs_self _).trans he
  have hl6 : Real.log (x ^ 6) = 6 * Real.log x := by rw [Real.log_pow]; norm_num
  refine (pow_le_pow_left₀ (norm_nonneg _) (hz r hr).1 4).trans ?_
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by linarith)]
  push_cast
  linarith only [hh, hl6]

private lemma continuous_fourth {r : ℝ} (hr : r ≠ 1) : Continuous (fourth r) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hn : line r t ≠ 1 := fun h => hr (by simpa using congrArg Complex.re h)
  exact ((differentiableAt_riemannZeta hn).continuousAt.comp
    (f := line r) (by unfold line; fun_prop)).norm.pow 4

private lemma upper_mean : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 10 ≤ (N : ℝ) → 20 ≤ 1 + Real.log N →
    ∀ r : ℝ, r = 1 / 2 ∨ r = 3 / 2 →
    (∫ t in (10 : ℝ)..N, fourth r t) ≤ C * N * (1 + Real.log N) ^ 5 := by
  obtain ⟨C, hc, h⟩ := CriticalMean.critical_mean
  let A := ‖riemannZeta (3 / 2)‖ ^ 4
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨C + A, by positivity, fun N hn hl r hr => ?_⟩
  have hl0 : 0 < 1 + Real.log N := by linarith
  rcases hr with rfl | rfl
  · refine le_trans (b := C * N * (1 + Real.log N) ^ 5) ?_ ?_
    · simpa only [fourth, line, ofReal_div, ofReal_one, ofReal_ofNat] using h N hn hl
    · gcongr; linarith
  have hb (t : ℝ) : fourth (3 / 2) t ≤ A := by
    have hs : 1 < (line (3 / 2) t).re := by norm_num
    have hs' : 1 < (3 / 2 : ℂ).re := by norm_num
    unfold fourth A
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← LSeries_one_eq_riemannZeta hs, ← LSeries_one_eq_riemannZeta hs']
    have h1 : (1 : ℕ → ℂ) = (fun _ => ↑(1 : ℝ)) := by ext; simp
    have hb := series_bound (LSeriesSummable_one_iff.mpr hs) (g := fun _ => 1)
      (by rw [← h1]; exact LSeriesSummable_one_iff.mpr hs) (fun n => by simp)
    rw [← h1, line_re, ofReal_div, ofReal_ofNat, ofReal_ofNat] at hb
    exact hb
  refine (intervalIntegral.integral_mono_on hn
    ((continuous_fourth (by norm_num : (3 / 2 : ℝ) ≠ 1)).intervalIntegrable _ _)
    intervalIntegrable_const (fun t _ => hb t)).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ (C + A) * N)
    (one_le_pow₀ (by linarith : 1 ≤ 1 + Real.log N)))
  nlinarith

private lemma weighted_integral {f : ℝ → ℝ} (hf : Continuous f) {T B : ℝ} (ht : 10 ≤ T)
    (hb : 0 ≤ B) (h : ∀ t ∈ Icc (10 : ℝ) T, (∫ u in (10 : ℝ)..t, f u) ≤ B * t) :
    (∫ t in (10 : ℝ)..T, f t / t) ≤ B * (1 + Real.log T) := by
  let F (t : ℝ) := ∫ u in (10 : ℝ)..t, f u
  have hF (t : ℝ) : HasDerivAt F (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hf' : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hz (t : ℝ) (h : t ∈ Icc (10 : ℝ) T) : 0 < t := by linarith [h.1]
  let g (t : ℝ) := (f t * t - F t) / t ^ 2 + B * t⁻¹
  have hg : IntervalIntegrable g volume 10 T := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht ?_
    refine (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => pow_ne_zero _ (hz t ht).ne')).add
      (continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (hz t ht).ne')))
  have hi : IntervalIntegrable (fun t => f t / t) volume 10 T :=
    (hf.continuousOn.div continuousOn_id (fun t ht => (hz t ht).ne')).intervalIntegrable_of_Icc ht
  refine (intervalIntegral.integral_mono_on ht hi hg (fun t hh => ?_)).trans ?_
  · have ht' := hz t hh
    have he : F t ≤ B * t := h t hh
    unfold g
    field_simp
    linarith
  have he : (∫ t in (10 : ℝ)..T, g t) =
      (F T / T + B * Real.log T) - (F 10 / 10 + B * Real.log 10) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => F t / t + B * Real.log t) _ hg
    intro t hh
    rw [uIcc_of_le ht] at hh
    have ht' := (hz t hh).ne'
    simpa only [g, mul_one] using ((hF t).fun_div (hasDerivAt_id' t) ht').fun_add
      ((Real.hasDerivAt_log ht').const_mul B)
  have hT : F T / T ≤ B := (div_le_iff₀ (by linarith : 0 < T)).mpr (h T ⟨ht, le_rfl⟩)
  rw [he, show F 10 = 0 by simp [F] ]
  linarith [mul_nonneg hb (Real.log_nonneg (show (1 : ℝ) ≤ 10 by norm_num))]

private lemma endpoints : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop, ∀ T, good x T →
    ∀ r : ℝ, r = 1 / 2 ∨ r = 3 / 2 → moment T r ≤ K * Real.log x ^ 6 := by
  obtain ⟨C, hc, h⟩ := upper_mean
  let A := Real.exp 20 + 2
  have ha : 1 ≤ A := by unfold A; linarith [Real.exp_pos 20]
  have ha' : 0 < A := by linarith
  refine ⟨C * A * 9 ^ 5 * 8, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (10 : ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 1 (Real.log A)))] with x hx hl T ht r hr
  change max 1 (Real.log A) ≤ Real.log x at hl
  have hL := (max_le_iff.mp hl).1
  have hL' := (max_le_iff.mp hl).2
  have hT := hx.trans (ht.large hx)
  have hT0 : 0 < T := by linarith
  have hlog : Real.log T ≤ 7 * Real.log x := by
    refine (Real.log_le_log hT0 ht.2.1).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hf := continuous_fourth (r := r) (by rcases hr with rfl | rfl <;> norm_num)
  let B := C * A * (9 * Real.log x) ^ 5
  have hl0 : 0 < Real.log x := by linarith
  have hb : 0 ≤ B := by unfold B; positivity
  refine (weighted_integral hf hT hb ?_).trans ?_
  · intro t hmem
    have ht0 : 0 < t := by linarith [hmem.1]
    let N := ⌈t + Real.exp 20⌉₊
    have hN : t + Real.exp 20 ≤ N := Nat.le_ceil _
    have htn : t ≤ N := by linarith [Real.exp_pos 20]
    have hn0 := ht0.trans_le htn
    have hna : (N : ℝ) ≤ A * t := by
      have h1 : (N : ℝ) < t + Real.exp 20 + 1 := Nat.ceil_lt_add_one (by positivity)
      unfold A
      nlinarith [hmem.1, Real.exp_pos 20]
    have hnL : 20 ≤ Real.log N := (Real.le_log_iff_exp_le hn0).mpr (by linarith)
    have hnl : 1 + Real.log N ≤ 9 * Real.log x := by
      have hh := Real.log_le_log hn0 hna
      rw [Real.log_mul ha'.ne' ht0.ne'] at hh
      linarith [Real.log_le_log ht0 hmem.2]
    refine (intervalIntegral.integral_mono_interval le_rfl hmem.1 htn
      (.of_forall fun _ => fourth_nonneg _ _) (hf.intervalIntegrable _ _)).trans ?_
    refine (h N (hmem.1.trans htn) (by linarith) r hr).trans ?_
    calc
      _ ≤ C * (A * t) * (9 * Real.log x) ^ 5 := by gcongr
      _ = B * t := by unfold B; ring
  · calc
      _ ≤ B * (8 * Real.log x) := mul_le_mul_of_nonneg_left (by linarith) hb
      _ = _ := by unfold B; ring

private def mirror (r : ℝ) (z : ℂ) := riemannZeta z ^ 2 * riemannZeta (2 * r - z) ^ 2 * I / (z - r)

private lemma mirror_line {r t : ℝ} (ht : 0 < t) :
    mirror r (line r t) = ↑(fourth r t / t) := by
  have he : 2 * (r : ℂ) - line r t = conj (line r t) := by
    apply Complex.ext <;> simp
    ring
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  rw [mirror, he, riemannZeta_conj, ← mul_pow, mul_conj, normSq_eq_norm_sq, fourth,
    ofReal_div, ofReal_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, ofReal_pow _ 2,
    show line r t - r = (t : ℂ) * I by unfold line; ring]
  field_simp
  push_cast
  ring

private lemma mirror_norm {r t : ℝ} (ht : 0 < t) (u : ℝ) :
    ‖mirror r (line u t)‖ ≤ (fourth u t / t + fourth (2 * r - u) t / t) / 2 := by
  have he : 2 * (r : ℂ) - line u t = conj (line (2 * r - u) t) := by
    apply Complex.ext <;> simp
  have hh : t ≤ ‖line u t - r‖ := by simpa using im_le_norm (line u t - r)
  rw [mirror, he, riemannZeta_conj, norm_div, norm_mul, norm_mul, norm_I, mul_one,
    norm_pow, norm_pow, norm_conj]
  refine (div_le_div_of_nonneg_left (by positivity) ht hh).trans ?_
  unfold fourth
  field_simp
  nlinarith [sq_nonneg (‖riemannZeta (line u t)‖ ^ 2 - ‖riemannZeta (line (2 * r - u) t)‖ ^ 2)]

private lemma moment_int {T : ℝ} (ht : 10 ≤ T) (r : ℝ) :
    IntervalIntegrable (fun t => fourth r t / t) volume 10 T := by
  refine ContinuousOn.intervalIntegrable_of_Icc ht fun t h => ?_
  have ht0 : 0 < t := by linarith [h.1]
  have hn : line r t ≠ 1 := fun e => ht0.ne' (by simpa using congrArg Complex.im e)
  have hh := (differentiableAt_riemannZeta hn).continuousAt.comp
    (f := line r) (by unfold line; fun_prop : ContinuousAt (line r) t)
  exact ((hh.norm.pow 4).div continuousAt_id ht0.ne').continuousWithinAt

private lemma reflect : ∃ K : ℝ, 0 ≤ K ∧ ∀ x T : ℝ, 10 ≤ x → good x T →
    ∀ r e : ℝ, r ∈ Icc (1 / 2 : ℝ) (3 / 2) → e ∈ Icc (1 / 2 : ℝ) (3 / 2) →
      2 * r - e ∈ Icc (1 / 2 : ℝ) (3 / 2) →
      moment T r ≤ K + (moment T e + moment T (2 * r - e)) / 2 := by
  refine ⟨2 * 30 ^ 4, by positivity, fun x T hx ht r e hr he hr' => ?_⟩
  have hT := hx.trans (ht.large hx)
  have hlen : |e - r| ≤ 1 := abs_le.mpr (by constructor <;> linarith [he.1, he.2, hr.1, hr.2])
  have hbound (t : ℝ) (h : t = 10 ∨ t = T) (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
      fourth u t / t ≤ 30 ^ 4 := by
    rcases h with rfl | rfl
    · have hn : line u 10 ≠ 1 := by intro h; have := congrArg Complex.im h; norm_num at this
      have hz := norm_riemannZeta_le_of_re_pos (s := line u 10)
        (by rw [line_re]; linarith [hu.1]) hn
      have hl : 10 ≤ ‖line u 10 - 1‖ := by simpa using im_le_norm (line u 10 - 1)
      have hh : ‖line u 10‖ ≤ 12 := by
        refine (norm_le_abs_re_add_abs_im _).trans ?_
        rw [line_re, line_im, abs_of_pos (by linarith [hu.1]),
          abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        linarith [hu.2]
      rw [line_re] at hz
      have hb : ‖riemannZeta (line u 10)‖ ≤ 30 := by
        refine hz.trans ?_
        have h1 := div_le_self (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 1 ≤ ‖line u 10 - 1‖)
        have h2 : ‖line u 10‖ / u ≤ 24 :=
          (div_le_iff₀ (by linarith [hu.1])).mpr (by linarith [hu.1])
        linarith
      exact (div_le_self (fourth_nonneg u 10) (by norm_num)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hb 4)
    · exact ((div_le_one (by linarith : 0 < t)).mpr ((ht.2.2 u hu.1).trans (ht.large hx))).trans
        (by norm_num)
  have hor (t : ℝ) (h : t = 10 ∨ t = T) : ‖∫ u in r..e, mirror r (line u t)‖ ≤ 30 ^ 4 := by
    have ht0 : 0 < t := by rcases h with rfl | rfl <;> linarith
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := (30 : ℝ) ^ 4) ?_)
      (mul_le_of_le_one_right (by positivity) hlen)
    intro u hu
    have hu' := uIoc_subset_uIcc hu
    rw [mem_uIcc] at hu'
    have h1 : u ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
      rcases hu' with ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> linarith [hr.1, hr.2, he.1, he.2]
    have h2 : 2 * r - u ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
      rcases hu' with ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2]
    exact (mirror_norm ht0 u (r := r)).trans (by linarith [hbound t h _ h1, hbound t h _ h2])
  have hz := (RectilinearRectangle.ofBounds r e 10 T).boundaryIntegral_eq_zero (f := mirror r) (by
    intro z hz
    have hi : z.im ∈ uIcc (10 : ℝ) T := by
      simpa using (show z.im ∈ uIcc (RectilinearRectangle.ofBounds r e 10 T).first.im
        (RectilinearRectangle.ofBounds r e 10 T).second.im from hz.2)
    rw [uIcc_of_le hT] at hi
    have h1 : z ≠ 1 := by intro h; norm_num [h] at hi
    have h2 : 2 * (r : ℂ) - z ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith [hi.1]
    have h3 : z - r ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith [hi.1]
    have hd := differentiableAt_riemannZeta h1
    have hd' := (differentiableAt_riemannZeta h2).comp z (f := fun w : ℂ => 2 * r - w)
      (by fun_prop)
    exact ((((hd.pow 2).mul (hd'.pow 2)).mul_const I).div
      (differentiableAt_id.sub_const _) h3).differentiableWithinAt)
  simp only [RectilinearRectangle.boundaryIntegral, RectilinearRectangle.ofBounds_first_re,
    RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_re,
    RectilinearRectangle.ofBounds_second_im, sub_eq_zero] at hz
  have hv : (∫ t in (10 : ℝ)..T, mirror r (line r t)) = ↑(moment T r) := by
    rw [moment, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t hh => mirror_line ?_
    rw [uIcc_of_le hT] at hh
    linarith [hh.1]
  have hu : ‖∫ t in (10 : ℝ)..T, mirror r (line e t)‖ ≤
      (moment T e + moment T (2 * r - e)) / 2 := by
    have ha := moment_int hT e
    have hb := moment_int hT (2 * r - e)
    unfold moment
    rw [← intervalIntegral.integral_add ha hb, ← intervalIntegral.integral_div]
    refine intervalIntegral.norm_integral_le_of_norm_le hT (.of_forall fun t hh => ?_)
      ((ha.add hb).div_const _)
    exact mirror_norm (by linarith [hh.1]) e
  have hh : moment T r ≤ ‖I • (∫ t in (10 : ℝ)..T, mirror r (line r t))‖ := by
    rw [hv, norm_smul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  unfold line at hh hu hor
  rw [← hz] at hh
  refine hh.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · exact (norm_sub_le _ _).trans ((add_le_add (hor _ (.inl rfl)) (hor _ (.inr rfl))).trans_eq
      (by ring))
  · rwa [norm_smul, norm_I, one_mul]

private lemma strip : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop, ∀ T, good x T →
    ∀ r ∈ Icc (1 / 2 : ℝ) (3 / 2), moment T r ≤ K * Real.log x ^ 6 := by
  obtain ⟨B, hb, he⟩ := endpoints
  obtain ⟨A, ha, hr⟩ := reflect
  refine ⟨2 * A + B, by positivity, ?_⟩
  filter_upwards [he, eventually_ge_atTop (10 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hend hx hl T ht r hr'
  change 1 ≤ Real.log x at hl
  have hT := hx.trans (ht.large hx)
  let f (u t : ℝ) := fourth u (max 10 t) / max 10 t
  have hf : Continuous (Function.uncurry f) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hp : 0 < max 10 p.2 := by positivity
    have hn : line p.1 (max 10 p.2) ≠ 1 := fun h => hp.ne' (by simpa using congrArg Complex.im h)
    have hz := (differentiableAt_riemannZeta hn).continuousAt.comp
      (f := fun q : ℝ × ℝ => line q.1 (max 10 q.2)) (by unfold line; fun_prop)
    exact (hz.norm.pow 4).div (by fun_prop) hp.ne'
  have hm : Continuous (moment T) := by
    have he : moment T = fun u => ∫ t in (10 : ℝ)..T, f u t := by
      funext u
      refine intervalIntegral.integral_congr fun t h => ?_
      rw [uIcc_of_le hT] at h
      simp [f, max_eq_right h.1]
    rw [he]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_const
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr'⟩ hm.continuousOn
  obtain ⟨e, h1, h2, h3⟩ : ∃ e : ℝ, (e = 1 / 2 ∨ e = 3 / 2) ∧
      e ∈ Icc (1 / 2 : ℝ) (3 / 2) ∧ 2 * u - e ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    rcases le_total u 1 with h | h
    · exact ⟨1 / 2, .inl rfl, by constructor <;> norm_num, by constructor <;> linarith [hu.1]⟩
    · exact ⟨3 / 2, .inr rfl, by constructor <;> norm_num, by constructor <;> linarith [hu.2]⟩
  refine (hmax hr').trans ?_
  have hl' : 1 ≤ Real.log x ^ 6 := one_le_pow₀ hl
  have hu' : moment T (2 * u - e) ≤ moment T u := hmax h3
  have hb' := hend T ht e h1
  have ha' := hr x T hx ht u e hu h2 h3
  have hm' : moment T u ≤ 2 * A + B * Real.log x ^ 6 := by linarith only [ha', hb', hu']
  refine hm'.trans ?_
  rw [add_mul]
  exact add_le_add_left (le_mul_of_one_le_right (by positivity) hl') _

private lemma uniform_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop, ∀ T, good x T →
    ∀ r ∈ Icc (1 / 2 : ℝ) (3 / 4),
      (∫ t in (-T)..T, fourth r t / ‖line r t‖) ≤ K * Real.log x ^ 6 := by
  obtain ⟨K, hk, h⟩ := strip
  refine ⟨2 * (10 * (2 * 30 ^ 4) + K), by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (10 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hh hx hl T ht r hr
  change 1 ≤ Real.log x at hl
  have hT := hx.trans (ht.large hx)
  let f (t : ℝ) := fourth r t / ‖line r t‖
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : r ≠ 1 := by linarith [hr.2]
  have hnorm (t : ℝ) : r ≤ ‖line r t‖ := by simpa using re_le_norm (line r t)
  have hf : Continuous f := (continuous_fourth hr1).div (by unfold line; fun_prop)
    (fun t => (hr0.trans_le (hnorm t)).ne')
  have he (t : ℝ) : f (-t) = f t := by
    have e : line r (-t) = conj (line r t) := by apply Complex.ext <;> simp
    unfold f
    rw [fourth_neg, e, norm_conj]
  have he' : (∫ t in (-T)..0, f t) = ∫ t in (0 : ℝ)..T, f t := by
    simpa only [he, neg_zero] using (intervalIntegral.integral_comp_neg (a := 0) (b := T) f).symm
  have hi : (∫ t in (0 : ℝ)..10, f t) ≤ 10 * (2 * 30 ^ 4) := by
    have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 10) : f t ≤ 2 * 30 ^ 4 := by
      have hn : line r t ≠ 1 := fun e => hr1 (by simpa using congrArg Complex.re e)
      have hz := norm_riemannZeta_le_of_re_pos (s := line r t) (by simpa using hr0) hn
      rw [line_re] at hz
      have hu : ‖line r t‖ ≤ 11 := by
        refine (norm_le_abs_re_add_abs_im _).trans ?_
        rw [line_re, line_im, abs_of_pos hr0, abs_of_nonneg ht.1]
        linarith [ht.2, hr.2]
      have hd : 1 / 4 ≤ ‖line r t - 1‖ := by
        have e := abs_re_le_norm (line r t - 1)
        rw [sub_re, line_re, one_re] at e
        linarith [neg_le_abs (r - 1), hr.2]
      have hb : ‖riemannZeta (line r t)‖ ≤ 30 := by
        have h1 : 1 / ‖line r t - 1‖ ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        have h2 : ‖line r t‖ / r ≤ 22 := (div_le_iff₀ hr0).mpr (by linarith [hr.1])
        linarith
      exact (div_le_iff₀ (hr0.trans_le (hnorm t))).mpr
        ((pow_le_pow_left₀ (norm_nonneg _) hb 4).trans (by linarith [hnorm t, hr.1]))
    refine (intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 10)
      (hf.intervalIntegrable _ _) intervalIntegrable_const hb).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hj : (∫ t in (10 : ℝ)..T, f t) ≤ K * Real.log x ^ 6 := by
    refine le_trans ?_ (hh T ht r ⟨hr.1, by linarith [hr.2]⟩)
    exact intervalIntegral.integral_mono_on hT (hf.intervalIntegrable _ _) (moment_int hT r)
      fun t ht => div_le_div_of_nonneg_left (fourth_nonneg _ _) (by linarith [ht.1])
        ((le_abs_self t).trans (line_norm r t))
  change (∫ t in (-T)..T, f t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-T) 0)
    (hf.intervalIntegrable 0 T), he', ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 10) (hf.intervalIntegrable 10 T)]
  linarith only [hi, hj, one_le_pow₀ hl (n := 6)]

/-! ## Perron inversion at half-integers -/

private def coeff (n : ℕ) : ℂ := ↑(gcdSumMean n ^ 2 : ℝ)
private def mid (x : ℝ) := (⌊x⌋₊ : ℝ) + 1 / 2
private def partialSum (x : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gcdSumMean n ^ 2
private def vertical (f : ℂ → ℂ) (r T : ℝ) := ∫ t in (-T)..T, f (line r t)
private def factor : ℂ := 1 / (2 * Real.pi)
private def kernel (w : ℝ) (s : ℂ) := LSeries coeff s * ((w : ℂ) ^ s / s)

private lemma coeff_le (n : ℕ) : ‖coeff n‖ ≤ (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coeff, gcdSumMean]
  rw [coeff, Complex.norm_of_nonneg (sq_nonneg _), gcdSumMean_eq_sum_totient_div hn]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  calc
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
      refine Finset.sum_le_sum fun d hd => div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast Nat.totient_le d
    _ ≤ n := by simpa using (show (n.divisors.card : ℝ) ≤ n by
      exact_mod_cast Nat.card_divisors_le_self n)

private lemma mid_bounds {x : ℝ} (hx : 10 ≤ x) :
    x - 1 / 2 ≤ mid x ∧ mid x ≤ x + 1 / 2 := by
  unfold mid
  constructor <;> linarith [Nat.floor_le (show 0 ≤ x by linarith), Nat.lt_floor_add_one x]

private lemma log_gap {x : ℝ} (hx : 10 ≤ x) {n : ℕ} (hn : 0 < n) :
    1 / (4 * x) ≤ |Real.log (mid x / n)| := by
  obtain ⟨hl, hu⟩ := mid_bounds hx
  have hw : 0 < mid x := by linarith
  have h0 : 0 < x := by linarith
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  rcases le_or_gt n ⌊x⌋₊ with he | he
  · have he' : (n : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast he
    have hd : (n : ℝ) + 1 / 2 ≤ mid x := by unfold mid; linarith
    refine le_trans ?_ ((Real.one_sub_inv_le_log_of_pos (div_pos hw h)).trans (le_abs_self _))
    rw [inv_div]
    field_simp
    nlinarith
  · have he' : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast he
    have hd : mid x + 1 / 2 ≤ (n : ℝ) := by unfold mid; linarith
    refine le_trans ?_ (neg_le_abs _)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hw h)
    have hh : mid x / n ≤ mid x / (mid x + 1 / 2) := by gcongr
    have hh' : 1 / (4 * x) ≤ 1 - mid x / (mid x + 1 / 2) := by
      field_simp
      linarith
    linarith

private lemma expanded {w T : ℝ} (hw : 0 < w) (ht : 0 < T) :
    HasSum (fun n : ℕ => coeff n * PerronKernel.perronKernel (w / n) 4 T)
      (factor * vertical (kernel w) 4 T) := by
  let a : ℕ → ℝ → ℂ := fun n t => coeff n * ((↑(w / n : ℝ) : ℂ) ^ line 4 t / line 4 t)
  have h0 : coeff 0 = 0 := by simp [coeff, gcdSumMean]
  have hT : -T ≤ T := by linarith
  have hi (n : ℕ) : Integrable (a n) (volume.restrict (Ioc (-T) T)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a, h0]
    exact (PerronKernel.continuous_perronKernel_integrand (y := w / n) (c := 4)
      (by positivity) (by norm_num)).intervalIntegrable _ _ |>.const_mul _
  have he (n : ℕ) (t : ℝ) : a n t =
      LSeries.term coeff (line 4 t) n * ((w : ℂ) ^ line 4 t / line 4 t) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a, h0]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hp : (↑(w / n : ℝ) : ℂ) ^ line 4 t = (w : ℂ) ^ line 4 t / (n : ℂ) ^ line 4 t := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hw hn').ne'),
        ← Complex.ofReal_log (by positivity), Real.log_div hw.ne' hn'.ne', ofReal_sub, sub_mul,
        Complex.exp_sub, ofReal_log hw.le, ofReal_log hn'.le, ofReal_natCast,
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr hw.ne'),
        cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne')]
    unfold a
    rw [LSeries.term_of_ne_zero hn.ne', hp]
    ring
  have hs : Summable fun n => ∫ t in Ioc (-T) T, ‖a n t‖ := by
    refine Summable.of_norm_bounded (((Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 2)).mul_right (w ^ 4)).mul_right |T - -T|) fun n => ?_
    rw [← intervalIntegral.integral_of_le hT]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), he, norm_mul, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos hw, LSeries.norm_term_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hre : (line 4 t).re = 4 := by simp [line]
    have hz : 1 ≤ ‖line 4 t‖ := by linarith [re_le_norm (line 4 t)]
    rw [ite_eq_right hn.ne', hre, Real.rpow_ofNat, Real.rpow_ofNat]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    refine mul_le_mul ?_ (div_le_self (by positivity) hz) (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_right (coeff_le n) (by positivity : 0 ≤ (n : ℝ) ^ 4)).trans_eq
      (by field_simp)
  have ht' (t : ℝ) : ∑' n, a n t = kernel w (line 4 t) := by
    simp_rw [he, tsum_mul_right]
    rfl
  have h := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [ht', ← intervalIntegral.integral_of_le hT] at h
  refine (h.mul_left factor).congr_fun fun n => ?_
  unfold a PerronKernel.perronKernel factor line
  rw [intervalIntegral.integral_const_mul]
  ring

private lemma perron : ∃ K : ℝ, 0 ≤ K ∧ ∀ x T : ℝ, 10 ≤ x → good x T →
    ‖factor * vertical (kernel (mid x)) 4 T - (partialSum x : ℂ)‖ ≤ K := by
  let b (n : ℕ) : ℝ := 64 * (1 / (n : ℝ) ^ 2)
  have hb : Summable b := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  refine ⟨∑' n, b n, tsum_nonneg (fun n => by unfold b; positivity), fun x T hx hT => ?_⟩
  have hx0 : 0 < x := by linarith
  have ht := lt_of_lt_of_le (by positivity : 0 < x ^ 6) hT.1
  have hw : 0 < mid x := by unfold mid; positivity
  let f (n : ℕ) := coeff n * (if 1 < mid x / n then (1 : ℂ) else 0)
  have hp : HasSum f (partialSum x : ℂ) := by
    have he {n : ℕ} (hn : 0 < n) : 1 < mid x / n ↔ n ≤ ⌊x⌋₊ := by
      rw [lt_div_iff₀ (by positivity), one_mul]
      unfold mid
      constructor
      · intro h
        by_contra! hh
        have : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hh
        linarith
      · intro h
        have : (n : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h
        linarith
    have hs : (partialSum x : ℂ) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n := by
      rw [partialSum, ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      simp [f, (he h1).mpr h2, coeff]
    rw [hs]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp [f]
    rw [Finset.mem_Icc, not_and] at hn
    simp [f, he hn', hn hn']
  refine ((expanded hw ht).sub hp).norm_le_of_bounded hb.hasSum fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coeff, gcdSumMean, f, b]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hy := div_pos hw hn0
  have hd := log_gap hx hn
  have hy1 : mid x / n ≠ 1 := by
    intro e
    rw [e, Real.log_one, abs_zero] at hd
    exact (not_lt_of_ge hd) (by positivity)
  have h := PerronKernel.perron_bound hy hy1 (by norm_num : (0 : ℝ) < 4) ht
  have hpow : Real.exp (Real.log (mid x / n) * 4) = (mid x / n) ^ 4 := by
    rw [← Real.rpow_def_of_pos hy, Real.rpow_ofNat]
  rw [hpow] at h
  unfold f b
  rw [← mul_sub, norm_mul]
  have hgap := lt_of_lt_of_le (by positivity : 0 < 1 / (4 * x)) hd
  have hw' : mid x ≤ 2 * x := by linarith [(mid_bounds hx).2]
  calc
    _ ≤ (n : ℝ) ^ 2 * ((mid x / n) ^ 4 / |Real.log (mid x / n)| / T / Real.pi) :=
      mul_le_mul (coeff_le n) h (by positivity) (by positivity)
    _ ≤ (n : ℝ) ^ 2 * ((2 * x / n) ^ 4 / (1 / (4 * x)) / x ^ 6 / 1) := by
      have := hT.1
      have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      gcongr
    _ = 64 * (1 / (n : ℝ) ^ 2) / x := by field_simp; ring
    _ ≤ _ := div_le_self (by positivity) (by linarith)

/-! ## The polynomial from the pole at one -/

open Polynomial RectilinearRectangle intervalIntegral

private def rect (b T : ℝ) := ofBounds b 4 (-T) T
private def domain := {s : ℂ | 1 / 2 < s.re}
private def body (h : ℕ → ℂ) (w : ℝ) (s : ℂ) :=
  riemannZeta s ^ 4 / riemannZeta (2 * s) * LSeries h s * ((w : ℂ) ^ s / s)
private def conv (h : ℕ → ℂ) := ∀ s : ℂ, 0 < s.re → LSeriesSummable h s
private def pole (G : ℂ → ℂ) (k : ℕ) (L : ℝ) (s : ℂ) :=
  G s * Complex.exp ((s - 1) * L) / (s - 1) ^ (k + 1)

private lemma domain_open : IsOpen domain := isOpen_lt continuous_const continuous_re

private lemma in_domain {b T : ℝ} (hb : 1 / 2 < b) (hb' : b < 1) :
    (rect b T).carrier ⊆ domain := by
  intro s hs
  have hs' : s.re ∈ uIcc b 4 := by simpa [rect, carrier, Complex.Rectangle] using
    (show s.re ∈ uIcc (rect b T).first.re (rect b T).second.re from hs.1)
  rw [uIcc_of_le (by linarith : b ≤ 4)] at hs'
  exact hb.trans_le hs'.1

private def away := domain \ {1}

private lemma sides {b T : ℝ} (hb : 1 / 2 < b) (hb' : b < 1) (ht : 0 < T) :
    (∀ x ∈ [[b, (4 : ℝ)]], ((x : ℂ) + ↑(-T) * I) ∈ away) ∧
    (∀ x ∈ [[b, (4 : ℝ)]], ((x : ℂ) + ↑T * I) ∈ away) ∧
    (∀ y ∈ [[-T,T]], ((↑(4 : ℝ) : ℂ) + y * I) ∈ away) ∧
    (∀ y ∈ [[-T,T]], ((b : ℂ) + y * I) ∈ away) := by
  have hx (x : ℝ) (hx : x ∈ [[b, (4 : ℝ)]]) : 1 / 2 < x := by
    rw [uIcc_of_le (by linarith : b ≤ 4)] at hx
    exact hb.trans_le hx.1
  have h (x t : ℝ) (h : 1 / 2 < x) (h' : x ≠ 1 ∨ t ≠ 0) :
      (x : ℂ) + t * I ∈ away := by
    refine ⟨by simpa [domain] using h, fun he => ?_⟩
    change (x : ℂ) + t * I = 1 at he
    exact h'.elim (fun hx => hx (by simpa using congrArg Complex.re he))
      (fun ht => ht (by simpa using congrArg Complex.im he))
  exact ⟨fun x hh => h x _ (hx x hh) (.inr (by linarith)),
    fun x hh => h x _ (hx x hh) (.inr ht.ne'),
    fun y _ => h 4 y (by norm_num) (.inl (by norm_num)), fun y _ => h b y hb (.inl hb'.ne)⟩

private lemma split_boundary {b T : ℝ} (hb : 1 / 2 < b) (hb' : b < 1) (ht : 0 < T)
    {f g j : ℂ → ℂ} (hg : ContinuousOn g away) (hj : ContinuousOn j away)
    (he : ∀ z ∈ away, f z = g z + j z) :
    (rect b T).boundaryIntegral f = (rect b T).boundaryIntegral g +
      (rect b T).boundaryIntegral j := by
  obtain ⟨h0, h1, h2, h3⟩ := sides hb hb' ht
  have h {a c : ℝ} (u : ℝ → ℂ) (hu : Continuous u) (hm : ∀ t ∈ [[a,c]], u t ∈ away) :
      (∫ t in a..c, f (u t)) = (∫ t in a..c, g (u t)) + ∫ t in a..c, j (u t) := by
    refine (integral_congr (g := fun t => g (u t) + j (u t)) (fun t ht => he _ (hm t ht))).trans ?_
    exact integral_add (hg.comp hu.continuousOn hm).intervalIntegrable
      (hj.comp hu.continuousOn hm).intervalIntegrable
  simp only [rect, boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
    ofBounds_second_re, ofBounds_second_im, smul_eq_mul]
  rw [h (fun x => x + ↑(-T) * I) (by fun_prop) h0, h (fun x => x + ↑T * I) (by fun_prop) h1,
    h (fun y => ↑(4 : ℝ) + y * I) (by fun_prop) h2, h (fun y => ↑b + y * I) (by fun_prop) h3]
  ring

private lemma const_boundary (r : RectilinearRectangle) (a : ℂ) (f : ℂ → ℂ) :
    r.boundaryIntegral (fun z => a * f z) = a * r.boundaryIntegral f := by
  simp only [boundaryIntegral, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

private lemma primitive {b T : ℝ} (hb : 1 / 2 < b) (hb' : b < 1) (ht : 0 < T)
    {F f : ℂ → ℂ} (hf : ContinuousOn f away) (hF : ∀ z ∈ away, HasDerivAt F (f z) z) :
    (rect b T).boundaryIntegral f = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := sides hb hb' ht
  have hor (y : ℝ) (hy : ∀ x ∈ [[b, (4 : ℝ)]], ((x : ℂ) + y * I) ∈ away) :
      (∫ x in b..(4 : ℝ), f (x + y * I)) = F (↑(4 : ℝ) + y * I) - F (b + y * I) := by
    apply integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => F (x + y * I))
    · exact fun x hx => ((hF _ (hy x hx)).comp_add_const (x : ℂ) (y * I)).comp_ofReal
    · exact (hf.comp (by fun_prop) hy).intervalIntegrable
  have ver (x : ℝ) (hx : ∀ y ∈ [[-T,T]], ((x : ℂ) + y * I) ∈ away) :
      I • (∫ y in (-T)..T, f (x + y * I)) = F (x + T * I) - F (x + ↑(-T) * I) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    apply integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => F (x + y * I))
      (f' := fun y : ℝ => I * f (x + y * I))
    · intro y hy
      have hu : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
      exact (((hF _ (hx y hy)).comp (y : ℂ) hu).comp_ofReal).congr_deriv (mul_comm _ _)
    · exact (continuousOn_const.mul (hf.comp (by fun_prop) hx)).intervalIntegrable
  simp only [rect, boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
    ofBounds_second_re, ofBounds_second_im]
  rw [hor _ h0, hor _ h1, ver _ h2, ver _ h3]
  ring

private lemma pole_cont {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G domain) (k : ℕ) (L : ℝ) :
    ContinuousOn (pole G k L) away := by
  refine ((hg.continuousOn.mono (Set.sdiff_subset : away ⊆ domain)).mul
    (by fun_prop : ContinuousOn (fun s : ℂ => Complex.exp ((s - 1) * L)) away)).div
    (by fun_prop) (fun s hs => pow_ne_zero _ (sub_ne_zero.mpr hs.2))

-- Integrating a derivative around the rectangle gives the recursion
-- (k+1) P_{k+1}(G) = P_k(G') + X P_k(G).
private lemma pole_poly (k : ℕ) (G : ℂ → ℂ) (hg : DifferentiableOn ℂ G domain) :
    ∃ P : ℝ[X], ∀ L b T : ℝ, 1 / 2 < b → b < 1 → 0 < T →
      (factor * (-I) * (rect b T).boundaryIntegral (pole G k L)).re = P.eval L := by
  induction k generalizing G with
  | zero =>
    refine ⟨C (G 1).re, fun L b T hb hb' ht => ?_⟩
    let f := fun s : ℂ => G s * Complex.exp ((s - 1) * L)
    have hf : DifferentiableOn ℂ f domain := hg.mul (by fun_prop)
    have hd := (Complex.differentiableOn_dslope (c := 1) (domain_open.mem_nhds
      (show (1 : ℂ) ∈ domain by norm_num [domain]))).mpr hf
    have hi : ContinuousOn (fun s : ℂ => G 1 * (s - 1)⁻¹) away :=
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
        (fun _ hs => sub_ne_zero.mpr hs.2))
    have he (s : ℂ) (hs : s ∈ away) : pole G 0 L s = G 1 * (s - 1)⁻¹ + dslope f 1 s := by
      have hn : s ≠ 1 := hs.2
      have hn' := sub_ne_zero.mpr hn
      rw [dslope_of_ne f hn, slope_def_field, show f 1 = G 1 by simp [f] ]
      unfold pole f
      field_simp
      ring
    rw [split_boundary hb hb' ht hi (hd.continuousOn.mono sdiff_subset) he,
      boundaryIntegral_eq_zero _ (hd.mono (in_domain hb hb')), add_zero,
      const_boundary (rect b T) (G 1) (fun z => (z - 1)⁻¹), rect,
      boundaryIntegral_ofBounds_inv_sub_eq_two_pi_mul_I (w := 1) (by simpa using hb')
        (by norm_num) (by simpa using ht) (by simpa using ht), eval_C]
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    congr 1
    unfold factor
    field_simp
    ring_nf
    rw [I_sq]
    ring
  | succ k ih =>
    have hd := hg.deriv domain_open
    obtain ⟨P, hp⟩ := ih G hg
    obtain ⟨Q, hq⟩ := ih (deriv G) hd
    refine ⟨C ((k : ℝ) + 1)⁻¹ * (Q + X * P), fun L b T hb hb' ht => ?_⟩
    let f (s : ℂ) := pole (deriv G) k L s + (L : ℂ) * pole G k L s
    let j (s : ℂ) := -((k : ℂ) + 1) * pole G (k + 1) L s
    have hf : ContinuousOn f away :=
      (pole_cont hd k L).add (continuousOn_const.mul (pole_cont hg k L))
    have hj : ContinuousOn j away := continuousOn_const.mul (pole_cont hg _ L)
    have hder (s : ℂ) (hs : s ∈ away) : HasDerivAt (pole G k L) (f s + j s) s := by
      have hn : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2
      have hg' := (hg.differentiableAt (domain_open.mem_nhds hs.1)).hasDerivAt
      have hs' := (hasDerivAt_id' s).sub_const 1
      have hh := (hg'.mul (hs'.mul_const (L : ℂ)).cexp).div (hs'.pow (k + 1)) (pow_ne_zero _ hn)
      refine hh.congr_deriv ?_
      unfold f j pole
      simp only [Pi.pow_apply, Pi.mul_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      simp only [pow_succ]
      field_simp
      ring
    have he := primitive (f := fun s => f s + j s) hb hb' ht (hf.add hj) hder
    rw [split_boundary (f := fun s => f s + j s) hb hb' ht hf hj (fun _ _ => rfl),
      split_boundary (f := f) (j := fun s => (L : ℂ) * pole G k L s) hb hb' ht
        (pole_cont hd k L) (continuousOn_const.mul (pole_cont hg k L)) (fun _ _ => rfl)] at he
    unfold j at he
    rw [const_boundary, const_boundary] at he
    have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
    have hh : factor * (-I) * (rect b T).boundaryIntegral (pole G (k + 1) L) =
        ↑((k : ℝ) + 1)⁻¹ * (factor * (-I) * (rect b T).boundaryIntegral (pole (deriv G) k L) +
          L * (factor * (-I) * (rect b T).boundaryIntegral (pole G k L))) := by
      push_cast
      apply mul_left_cancel₀ hn
      rw [mul_inv_cancel_left₀ hn]
      linear_combination factor * I * he
    rw [hh, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, hq L b T hb hb' ht,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hp L b T hb hb' ht]
    simp

private lemma residue (h : ℕ → ℂ) (hh : conv h) : ∃ P : ℝ[X], ∀ w b T : ℝ,
    0 < w → 1 / 2 < b → b < 1 → 0 < T →
    (factor * (-I) * (rect b T).boundaryIntegral (body h w)).re = w * P.eval (Real.log w) := by
  let Z (s : ℂ) := ((s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1) * (Gammaℝ s)⁻¹
  let G (s : ℂ) := Z s ^ 4 / riemannZeta (2 * s) * LSeries h s / s
  have h0 (s : ℂ) (hs : s ∈ domain) : s ≠ 0 := by
    intro e
    norm_num [domain, e] at hs
  have hG : DifferentiableOn ℂ G domain := by
    intro s hs
    have h1 : 1 / 2 < s.re := hs
    have hn := h0 s hs
    have hd : DifferentiableAt ℂ Z s := by
      have hΓ : DifferentiableAt ℂ (fun z => (Gammaℝ z)⁻¹) s := differentiable_Gammaℝ_inv s
      have hd := differentiable_completedZeta₀ s
      unfold Z
      fun_prop
    have hs2 : 1 < (2 * s).re := by simp; linarith
    have hn2 := riemannZeta_ne_zero_of_one_le_re hs2.le
    have hz := (differentiableAt_riemannZeta (s := 2 * s)
      (by intro e; simp [e] at hs2)).comp s (f := fun z => 2 * z) (by fun_prop)
    have hl : DifferentiableWithinAt ℂ (LSeries h) domain s := by
      refine (LSeries_differentiableOn h).mono (s := domain) ?_ s hs
      intro z hz
      exact lt_of_le_of_lt (hh (1 / 2) (by norm_num)).abscissaOfAbsConv_le
        (by exact_mod_cast (show (1 / 2 : ℂ).re < z.re by norm_num; exact hz))
    exact ((((hd.pow 4).div hz hn2).differentiableWithinAt.mul hl).div
      differentiableWithinAt_id hn)
  obtain ⟨P, hp⟩ := pole_poly 3 G hG
  refine ⟨P, fun w b T hw hb hb' ht => ?_⟩
  have he (s : ℂ) (hs : s ∈ away) : body h w s = (w : ℂ) * pole G 3 (Real.log w) s + 0 := by
    have hn := h0 s hs.1
    have hn' : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2
    have hZ : Z s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_def_of_ne_zero hn, completedRiemannZeta_eq, ← neg_sub s 1]
      unfold Z
      rw [div_neg, sub_neg_eq_add, div_eq_mul_inv _ (Gammaℝ s), ← mul_assoc, mul_add,
        mul_one_div_cancel hn']
    have hw' : (w : ℂ) ^ s = w * Complex.exp ((s - 1) * Real.log w) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hw.ne'), ofReal_log hw.le,
        show Complex.log w * s = Complex.log w + (s - 1) * Complex.log w by ring,
        Complex.exp_add, Complex.exp_log (ofReal_ne_zero.mpr hw.ne')]
    unfold body pole G
    rw [hw', hZ, mul_pow]
    norm_num
    field_simp
  have hzero : (rect b T).boundaryIntegral (fun _ => (0 : ℂ)) = 0 :=
    boundaryIntegral_eq_zero _ (differentiableOn_const _)
  rw [split_boundary (g := fun s => (w : ℂ) * pole G 3 (Real.log w) s) hb hb' ht
      (continuousOn_const.mul (pole_cont hG 3 (Real.log w)))
      continuousOn_const he, hzero, add_zero, const_boundary,
    mul_left_comm (factor * -I) (w : ℂ), mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    hp _ b T hb hb' ht]

/-! ## Estimating the other three sides of the rectangle -/

private def edge (x : ℝ) := 1 / 2 + 1 / Real.log x
private def scale (x : ℝ) := x ^ (1 / 2 : ℝ) * Real.log x ^ 7

private lemma estimate (h : ℕ → ℂ) (hh : conv h) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 10 ≤ x →
    4 ≤ Real.log x → ∀ r t : ℝ, edge x ≤ r →
      ‖body h (mid x) (line r t)‖ ≤
        K * Real.log x * (mid x) ^ r * (fourth r t / ‖line r t‖) := by
  let M := ∑' n, ‖LSeries.term h (1 / 2) n‖
  have hm : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨2 * M, by positivity, fun x hx hl r t hr => ?_⟩
  have hl0 : 0 < Real.log x := by linarith
  have hi : 0 < 1 / Real.log x := by positivity
  unfold edge at hr
  have hr0 : 1 / 2 < r := by linarith
  let z := line r t
  have hz : z.re = r := line_re _ _
  have h2 : (2 * z).re = 2 * r := by simp [hz]
  have hb := bound_inv (s := 2 * z) (by rw [h2]; linarith)
  rw [h2] at hb
  have ha : 1 < 2 * r := by linarith
  have h0 : 0 < 2 * r := by linarith
  have hv := norm_riemannZeta_le_of_re_pos (s := ↑(2 * r : ℝ)) h0
    (fun e => ha.ne' (by simpa using congrArg Complex.re e))
  have he : ‖↑(2 * r : ℝ) - (1 : ℂ)‖ = 2 * r - 1 := by
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  rw [he, Complex.norm_of_nonneg h0.le, ofReal_re, div_self h0.ne'] at hv
  have hq : ‖riemannZeta (2 * z)‖⁻¹ ≤ 2 * Real.log x := by
    refine hb.trans (hv.trans ?_)
    have hd := one_div_le_one_div_of_le hi (by linarith : 1 / Real.log x ≤ 2 * r - 1)
    rw [one_div_one_div] at hd
    linarith
  have hs : ‖LSeries h z‖ ≤ M := by
    have h1 := hh z (by linarith)
    have h2 := hh (1 / 2) (by norm_num)
    unfold LSeriesSummable at h1 h2
    exact (norm_tsum_le_tsum_norm h1.norm).trans (h1.norm.tsum_le_tsum
      (LSeries.norm_term_le_of_re_le_re h (by norm_num [hz]; linarith)) h2.norm)
  have hw : 0 < mid x := by unfold mid; positivity
  unfold body fourth
  rw [norm_mul, norm_mul, norm_div, norm_pow, norm_div, norm_cpow_eq_rpow_re_of_pos hw,
    line_re, div_eq_mul_inv (‖riemannZeta _‖ ^ 4)]
  calc
    _ ≤ ‖riemannZeta z‖ ^ 4 * (2 * Real.log x) * M * (mid x ^ r / ‖z‖) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity))
        hs (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold z; ring

private lemma shift (h : ℕ → ℂ) (hh : conv h)
    (hf : ∀ s : ℂ, 1 < s.re → LSeries coeff s =
      riemannZeta s ^ 4 / riemannZeta (2 * s) * LSeries h s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop, ∀ T, good x T →
      ‖factor * vertical (kernel (mid x)) 4 T - factor * (-I) *
        (rect (edge x) T).boundaryIntegral (body h (mid x))‖ ≤ K * scale x := by
  obtain ⟨K, hk, he⟩ := estimate h hh
  obtain ⟨A, ha, hu⟩ := uniform_bound
  refine ⟨‖factor‖ * (K * 6 * A + 2 * (16 * K * 4)), by positivity, ?_⟩
  filter_upwards [hu, eventually_ge_atTop (10 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4)] with x hmean hx hl T ht
  change 4 ≤ Real.log x at hl
  have hL : 0 < Real.log x := by linarith
  have hx0 : 0 < x := by linarith
  have hT : 0 < T := hx0.trans_le (ht.large hx)
  have hb : 1 / 2 ≤ edge x := le_add_of_nonneg_right (by positivity)
  have hb' : edge x ≤ 3 / 4 := by
    unfold edge
    linarith [(div_le_iff₀ hL).mpr (by linarith : 1 ≤ 1 / 4 * Real.log x)]
  have hw : 1 ≤ mid x := by linarith [(mid_bounds hx).1]
  have hw' : mid x ≤ 2 * x := by linarith [(mid_bounds hx).2]
  have hw0 : 0 < mid x := by linarith
  have hs : 1 ≤ scale x := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) (by norm_num)) (one_le_pow₀ (by linarith))
  let f := body h (mid x)
  have hor (t : ℝ) (ht' : t = T ∨ t = -T) :
      ‖∫ u in edge x..(4 : ℝ), f (line u t)‖ ≤ 16 * K * 4 * scale x := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 16 * K) ?_).trans
      ((mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith) :
        |4 - edge x| ≤ 4) (by positivity)).trans (le_mul_of_one_le_right (by positivity) hs))
    intro u hu
    rw [uIoc_of_le (by linarith : edge x ≤ 4)] at hu
    have hbound : fourth u t ≤ x := by
      rcases ht' with rfl | hneg
      · exact ht.2.2 _ (hb.trans hu.1.le)
      · rw [hneg, fourth_neg]; exact ht.2.2 _ (hb.trans hu.1.le)
    have hnorm : x ^ 6 ≤ ‖line u t‖ := by
      refine ht.1.trans (le_trans ?_ (line_norm u t))
      rcases ht' with h | h <;> simp [h, abs_of_pos hT]
    have hp : mid x ^ u ≤ (2 * x) ^ 4 := by
      refine (Real.rpow_le_rpow_of_exponent_le hw hu.2).trans ?_
      rw [Real.rpow_ofNat]
      gcongr
    refine (he x hx hl u t hu.1.le).trans ?_
    calc
      _ ≤ K * x * (2 * x) ^ 4 * (x / x ^ 6) := by
        have := Real.log_le_self hx0.le
        have := fourth_nonneg u t
        gcongr
      _ = _ := by field_simp; ring
  have hwL : mid x ^ edge x ≤ 6 * x ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (2 * x) ^ edge x := Real.rpow_le_rpow hw0.le hw' (by linarith)
      _ = 2 ^ edge x * (x ^ (1 / 2 : ℝ) * Real.exp 1) := by
        rw [Real.mul_rpow (by norm_num) hx0.le, edge, Real.rpow_add hx0,
          Real.rpow_def_of_pos hx0 (1 / Real.log x), mul_one_div_cancel hL.ne']
      _ ≤ 2 * (x ^ (1 / 2 : ℝ) * 3) := by
        have hh := Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : edge x ≤ 1)
        have hh' : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        gcongr
      _ = _ := by ring
  have hv : ‖vertical f (edge x) T‖ ≤ K * 6 * A * scale x := by
    have hc : Continuous (fun t => fourth (edge x) t / ‖line (edge x) t‖) := by
      apply (continuous_fourth (by linarith : edge x ≠ 1)).div (by unfold line; fun_prop)
      intro t
      exact (lt_of_lt_of_le (by linarith : 0 < edge x)
        (by simpa using re_le_norm (line (edge x) t))).ne'
    refine (intervalIntegral.norm_integral_le_of_norm_le (neg_le_self hT.le)
      (.of_forall fun t _ => he x hx hl _ t le_rfl)
      ((hc.intervalIntegrable _ _).const_mul _)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hmean T ht (edge x) ⟨hb, hb'⟩) (by positivity)).trans ?_
    calc
      _ ≤ K * Real.log x * (6 * x ^ (1 / 2 : ℝ)) * (A * Real.log x ^ 6) := by gcongr
      _ = _ := by unfold scale; ring
  have hright : vertical (kernel (mid x)) 4 T = vertical f 4 T := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold kernel f body
    rw [hf _ (by norm_num [line])]
  let H (t : ℝ) := ∫ u in edge x..(4 : ℝ), f (line u t)
  have hrect : (rect (edge x) T).boundaryIntegral f =
      H (-T) - H T + I * vertical f 4 T - I * vertical f (edge x) T := by
    simp only [rect, boundaryIntegral, ofBounds_first_re, ofBounds_first_im,
      ofBounds_second_re, ofBounds_second_im, H, vertical, line, smul_eq_mul]
  rw [hright, hrect, show factor * vertical f 4 T - factor * -I *
      (H (-T) - H T + I * vertical f 4 T - I * vertical f (edge x) T) =
      factor * (vertical f (edge x) T + I * (H (-T) - H T)) by
        ring_nf; rw [I_sq]; ring, norm_mul]
  have hhor : ‖I * (H (-T) - H T)‖ ≤ 2 * (16 * K * 4 * scale x) := by
    rw [norm_mul, norm_I, one_mul, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hor _ (.inr rfl)) (hor _ (.inl rfl)))
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hv hhor))
    (norm_nonneg factor)).trans_eq (by ring)

private lemma poly_small (P : ℝ[X]) : (fun t : ℝ => P.eval (Real.log t)) =o[atTop]
    fun t => t ^ (1 / 2 : ℝ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a =>
    simpa only [eval_monomial, Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (n : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left a

private lemma rounding (P : ℝ[X]) : ∀ᶠ x : ℝ in atTop,
    |mid x * P.eval (Real.log (mid x)) - x * P.eval (Real.log x)| ≤ scale x := by
  let f (t : ℝ) := t * P.eval (Real.log t)
  let Q := P + derivative P
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt f (Q.eval (Real.log t)) t := by
    have h := (P.hasDerivAt (Real.log t)).comp t (Real.hasDerivAt_log ht.ne')
    refine ((hasDerivAt_id' t).fun_mul h).congr_deriv ?_
    simp only [Function.comp_apply, Q, eval_add]
    field_simp
  obtain ⟨M, hm⟩ := eventually_atTop.mp ((poly_small Q).def (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop (10 : ℝ), eventually_ge_atTop (M + 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx hx' hl
  change 1 ≤ Real.log x at hl
  have hx0 : 0 < x := by linarith
  obtain ⟨ha, hb⟩ := mid_bounds hx
  have hle {a b : ℝ} (hab : a ≤ b) (hal : x - 1 / 2 ≤ a) (hbu : b ≤ x + 1 / 2)
      (hba : b - a ≤ 1 / 2) : |f b - f a| ≤ scale x := by
    have hd (t : ℝ) (ht : t ∈ Icc a b) := hder t (by linarith [ht.1])
    have he (t : ℝ) (ht : t ∈ Ico a b) : ‖Q.eval (Real.log t)‖ ≤ 2 * x ^ (1 / 2 : ℝ) := by
      have ht0 : 0 < t := by linarith [ht.1]
      have h := hm t (by linarith [ht.1])
      rw [one_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ (1 / 2 : ℝ))] at h
      refine h.trans ?_
      calc
        _ ≤ (2 * x) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow ht0.le (by linarith [ht.2]) (by norm_num)
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) hx0.le]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
            (by norm_num)) (by positivity)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
      (f' := fun t => Q.eval (Real.log t)) (fun t ht => (hd t ht).hasDerivWithinAt) he
      b ⟨hab, le_rfl⟩
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    unfold scale
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((show 2 * (b - a) ≤ 1 by linarith).trans
      (one_le_pow₀ hl)) (by positivity)
  rcases le_total x (mid x) with h | h
  · exact hle h (by linarith) hb (by linarith)
  · rw [abs_sub_comm]
    exact hle h ha (by linarith) (by linarith)

end MeanSquareContour

open MeanSquareContour Complex Filter Asymptotics Polynomial

/-- **Asymptotic formula for the second moment of the mean gcd-sum function.** For $n \ge 1$ let
$A(n) = \frac{1}{n} \sum_{j=1}^{n} \gcd(j, n)$ be the mean gcd-sum function. There are a real
polynomial $P$ and a real constant $C$ such that, as $x \to \infty$,

$$\sum_{1 \le n \le x} A(n)^2 = x P(\log x) +
O\left(x^{1/2} \exp\left(C (\log \log x)^2\right)\right).$$

Source: M. S. Datt, Ekta Soni, and A. Sankaranarayanan, *On the Asymptotic Formula for the
Gcd-Sum Function*, INTEGERS 26 (2026), Article A70, Theorem 1 (`integers-2026-A70-thm-1`). -/
public theorem sum_gcdSumMean_sq_asymptotic :
    ∃ (P : ℝ[X]) (C : ℝ),
      (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gcdSumMean n ^ 2 - x * P.eval (Real.log x))
        =O[atTop] fun x => x ^ (1 / 2 : ℝ) * Real.exp (C * Real.log (Real.log x) ^ 2) := by
  obtain ⟨h, hh, he⟩ := LSeries_gcdSumMean_sq_eq_riemannZeta_pow_four_div
  obtain ⟨P, hp⟩ := residue h hh
  obtain ⟨K, hk, hs⟩ := shift h hh he
  obtain ⟨D, hd, hd'⟩ := perron
  refine ⟨P, 7, isBigO_iff.mpr ⟨D + K + 1, ?_⟩⟩
  filter_upwards [good_height, hs, rounding P, eventually_ge_atTop (10 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop 1)] with x hg hshift hr hx hl hl'
  change 4 ≤ Real.log x at hl
  change 1 ≤ Real.log (Real.log x) at hl'
  obtain ⟨T, ht⟩ := hg
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have ht0 := lt_of_lt_of_le (by positivity : 0 < x ^ 6) ht.1
  have hb : 1 / 2 < edge x := by unfold edge; exact lt_add_of_pos_right _ (by positivity)
  have hb' : edge x < 1 := by
    unfold edge
    linarith [(div_lt_iff₀ hl0).mpr (by linarith : 1 < 1 / 2 * Real.log x)]
  have hres := hp (mid x) (edge x) T (by unfold mid; positivity) hb hb' ht0
  have h1 := (abs_re_le_norm _).trans (hd' x T hx ht)
  have h2 := (abs_re_le_norm _).trans (hshift T ht)
  rw [sub_re, ofReal_re] at h1
  rw [sub_re, hres] at h2
  have hs1 : 1 ≤ scale x := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) (by norm_num)) (one_le_pow₀ (by linarith))
  have hs2 : scale x ≤ x ^ (1 / 2 : ℝ) * Real.exp (7 * Real.log (Real.log x) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    push_cast
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  change |partialSum x - x * P.eval (Real.log x)| ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ D + K + 1))
  rw [abs_le] at h1 h2 hr ⊢
  constructor <;> linarith only [h1, h2, hr, le_mul_of_one_le_right hd hs1]

end MetaMathlibExt
