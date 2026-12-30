/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.ArithmeticFunction.SquarefulTwoPowOmega
public import MathlibExt.NumberTheory.KFull
public import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Uniform fourth moment of the Riemann zeta function

`MetaMathlibExt.zeta_fourth_moment_le_uniform` bounds the fourth moment on vertical
lines with real part between one half and one by a constant times `T * Real.log T ^ 4`
for all sufficiently large heights `T`.

We bound the mean square of `ζ²` on dyadic intervals. On the critical line we subtract
a Dirichlet polynomial and its reflection under the functional equation, then bound the
remainder by interpolation. A second interpolation gives uniformity across the strip.
-/

open Complex MeasureTheory Finset
open scoped ComplexConjugate

namespace MetaMathlibExt
noncomputable section
namespace ZetaMoment
open Filter Topology
open DirichletPolynomial

-- Averaging translates of an interval gives two factors of frequency separation.
private def wave (y t : ℝ) := exp (↑y * I * t)

private lemma wave_norm (y t : ℝ) : ‖wave y t‖ = 1 := by
  simp [wave, norm_exp]

private lemma wave_integral (a b y : ℝ) (hy : y ≠ 0) :
    ‖∫ t in a..b, wave y t‖ ≤ 2 / |y| := by
  unfold wave
  rw [integral_exp_mul_complex (mul_ne_zero (ofReal_ne_zero.mpr hy) I_ne_zero),
    norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  gcongr
  apply (norm_sub_le _ _).trans
  change ‖wave y b‖ + ‖wave y a‖ ≤ 2
  rw [wave_norm, wave_norm]
  norm_num

private def delta (m n : ℕ) := m - n + (n - m)

private def K (m n : ℕ) : ℝ := 1 / (delta m n + 1 : ℝ) ^ 2

private lemma row (S : Finset ℕ) (m : ℕ) :
    ∑ n ∈ S, K m n ≤ 2 * ∑' k : ℕ, 1 / (k + 1 : ℝ) ^ 2 := by
  have hs : Summable (fun k : ℕ => 1 / (k + 1 : ℝ) ^ 2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  have part (s : Finset ℕ) (h : Set.InjOn (delta m) s) :
      ∑ n ∈ s, K m n ≤ ∑' k : ℕ, 1 / (k + 1 : ℝ) ^ 2 := by
    unfold K
    rw [← sum_image (f := fun k : ℕ => 1 / (k + 1 : ℝ) ^ 2) h]
    exact hs.sum_le_tsum _ (fun _ _ => by positivity)
  rw [← sum_filter_add_sum_filter_not S (fun n => m ≤ n), two_mul]
  apply add_le_add <;> apply part <;> intro i hi j hj he <;>
    simp [delta] at hi hj he <;> omega

private lemma gap {m n : ℕ} {R : ℝ} (hm : 1 ≤ m) (h : m < n) (hn : (n : ℝ) ≤ R) :
    (delta m n : ℝ) + 1 ≤ 2 * R * |Real.log n - Real.log m| := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
  have pm : 0 < (m : ℝ) := by linarith
  have pn : 0 < (n : ℝ) := by linarith
  have l := Real.log_le_sub_one_of_pos (div_pos pm pn)
  rw [Real.log_div pm.ne' pn.ne', le_sub_iff_add_le, le_div_iff₀ pn] at l
  rw [show delta m n = n - m by unfold delta; omega, Nat.cast_sub h.le]
  calc
    _ ≤ 2 * (n : ℝ) * (Real.log n - Real.log m) := by nlinarith
    _ ≤ _ := by
      rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log pm (by linarith : (m : ℝ) < n)))]
      gcongr
      exact sub_nonneg.mpr (Real.log_le_log pm (by linarith))

private def pair (R y : ℝ) :=
  (∫ t in -9 * R..9 * R, wave y t) * ∫ t in (0 : ℝ)..R, wave y t

private lemma pair_bound {R : ℝ} (p : 0 < R) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hM : (m : ℝ) ≤ R) (hN : (n : ℝ) ≤ R) :
    ‖pair R (Real.log n - Real.log m)‖ ≤ 18 * R ^ 2 * K m n := by
  by_cases e : m = n
  · subst n
    suffices ‖(9 : ℂ) * R + 9 * R‖ * R ≤ 18 * R ^ 2 by
      simpa [pair, wave, K, delta, abs_of_pos p] using this
    rw [show (9 : ℂ) * R + 9 * R = ↑(18 * R : ℝ) by push_cast; ring, norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact le_of_eq (by ring)
  have g : (delta m n : ℝ) + 1 ≤ 2 * R * |Real.log n - Real.log m| := by
    rcases lt_or_gt_of_ne e with h | h
    · exact gap hm h hN
    · rw [show delta m n = delta n m by unfold delta; omega, abs_sub_comm]
      exact gap hn h hM
  have d : Real.log n - Real.log m ≠ 0 := by
    intro h
    rw [h, abs_zero, mul_zero] at g
    linarith [Nat.cast_nonneg (α := ℝ) (delta m n)]
  have w (a b : ℝ) : ‖∫ t in a..b, wave (Real.log n - Real.log m) t‖ ≤
      4 * R / (delta m n + 1 : ℝ) := by
    refine (wave_integral _ _ _ d).trans ?_
    rw [div_le_div_iff₀ (abs_pos.mpr d) (by positivity)]
    linarith
  rw [pair, norm_mul]
  refine (mul_le_mul (w _ _) (w _ _) (norm_nonneg _) (by positivity)).trans ?_
  unfold K
  field_simp
  nlinarith

private def trig (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :=
  ∑ n ∈ S, c n * wave (-Real.log n) t

private lemma paired (S : Finset ℕ) (c : ℕ → ℂ) (R u : ℝ) :
    ((∫ t in -9 * R..9 * R, ‖trig S c (t + u)‖ ^ 2 : ℝ) : ℂ) =
    ∑ m ∈ S, ∑ n ∈ S, (c m * conj (c n) *
      (∫ t in -9 * R..9 * R, wave (Real.log n - Real.log m) t)) *
        wave (Real.log n - Real.log m) u := by
  have h (t : ℝ) : ((‖trig S c (t + u)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, (c m * conj (c n) * wave (Real.log n - Real.log m) t) *
        wave (Real.log n - Real.log m) u := by
    rw [← normSq_eq_norm_sq, ← mul_conj, trig, map_sum, sum_mul_sum]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    simp only [wave, map_mul, ← exp_conj, conj_ofReal, conj_I]
    rw [mul_mul_mul_comm, ← exp_add, mul_assoc (c m * _), ← exp_add]
    push_cast
    ring_nf
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    · intro n _
      apply Continuous.intervalIntegrable
      unfold wave
      fun_prop
  · intro m _
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop

private def A : ℝ := 1 + 36 * ∑' k : ℕ, 1 / (k + 1 : ℝ) ^ 2

private lemma Apos : 0 < A := by unfold A; positivity

private lemma energy {S : Finset ℕ} {R : ℝ} (p : 0 < R)
    (hs : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ R) (c : ℕ → ℂ) :
    ‖∑ m ∈ S, ∑ n ∈ S, c m * conj (c n) * pair R (Real.log n - Real.log m)‖ ≤
      A * R ^ 2 * ∑ m ∈ S, ‖c m‖ ^ 2 := by
  let f (m n : ℕ) := ‖c m‖ ^ 2 * K m n
  calc
    _ ≤ ∑ m ∈ S, ∑ n ∈ S, 9 * R ^ 2 * (f m n + f n m) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm =>
        (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_))
      rw [norm_mul, norm_mul, norm_conj]
      have h := pair_bound p (hs m hm).1 (hs n hn).1 (hs m hm).2 (hs n hn).2
      apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖c m‖ * ‖c n‖)).trans
      unfold f
      rw [show K n m = K m n by simp [K, delta, add_comm]]
      have hk : 0 ≤ K m n := by unfold K; positivity
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg R) hk)
        (sq_nonneg (‖c m‖ - ‖c n‖))]
    _ = 18 * R ^ 2 * ∑ m ∈ S, ∑ n ∈ S, f m n := by
      simp only [← mul_sum, sum_add_distrib]
      rw [sum_comm (f := fun m n => f n m)]
      ring
    _ ≤ _ := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro m _
      unfold f
      rw [← mul_sum]
      have h : 18 * ∑ n ∈ S, K m n ≤ A := by
        unfold A
        linarith [row S m]
      linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ R ^ 2 * ‖c m‖ ^ 2)]

private lemma mean {S : Finset ℕ} {R a b : ℝ} (p : 0 < R) (ha : -8 * R ≤ a)
    (hab : a ≤ b) (hb : b ≤ 8 * R) (hs : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ R)
    (c : ℕ → ℂ) :
    (∫ t in a..b, ‖trig S c t‖ ^ 2) ≤ A * R * ∑ m ∈ S, ‖c m‖ ^ 2 := by
  let F (u : ℝ) := ∫ t in -9 * R..9 * R, ‖trig S c (t + u)‖ ^ 2
  have hc : Continuous F := by
    rw [show F = _ from (funext fun u => (ofReal_re (F u)).symm)]
    simp_rw [F, paired]
    unfold wave
    fun_prop
  have h : ((∫ u in (0 : ℝ)..R, F u : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, c m * conj (c n) * pair R (Real.log n - Real.log m) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [F, paired]
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun n _ => ?_
        rw [intervalIntegral.integral_const_mul, mul_assoc (c m * _), pair]
      · intro n _
        apply Continuous.intervalIntegrable
        unfold wave
        fun_prop
    · intro m _
      apply Continuous.intervalIntegrable
      unfold wave
      fun_prop
  apply le_of_mul_le_mul_left _ p
  calc
    _ = ∫ _ in (0 : ℝ)..R, (∫ t in a..b, ‖trig S c t‖ ^ 2) := by simp
    _ ≤ ∫ u in (0 : ℝ)..R, F u := by
      refine intervalIntegral.integral_mono_on p.le intervalIntegrable_const
        (hc.intervalIntegrable _ _) ?_
      intro u hu
      unfold F
      rw [intervalIntegral.integral_comp_add_right (fun t => ‖trig S c t‖ ^ 2)]
      exact intervalIntegral.integral_mono_interval (by linarith [hu.2]) hab (by linarith [hu.1])
        (Eventually.of_forall fun t => sq_nonneg _)
        (Continuous.intervalIntegrable (by unfold trig wave; fun_prop) _ _)
    _ ≤ ‖((∫ u in (0 : ℝ)..R, F u : ℝ) : ℂ)‖ := by
      rw [norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ _ := by
      rw [h]
      exact (energy p hs c).trans (le_of_eq (by ring))

-- The partial sums of the Dirichlet series for ζ² have divisor counts as coefficients.
private def term (n : ℕ) (s : ℂ) := (n.divisors.card : ℂ) * exp (-(Real.log n : ℂ) * s)

private def P (N : ℕ) (s : ℂ) := ∑ n ∈ Ioc 0 N, term n s

private lemma diffP (N : ℕ) : Differentiable ℂ (P N) := by unfold P term; fun_prop

private def line (x t : ℝ) : ℂ := x + t * I

@[simp] private lemma line_re (x t : ℝ) : (line x t).re = x := by simp [line]
@[simp] private lemma line_im (x t : ℝ) : (line x t).im = t := by simp [line]

private def B (R : ℝ) := R * (1 + Real.log R) ^ 4

private lemma Bpos {R : ℝ} (p : 0 < R) : 0 ≤ B R := by unfold B; positivity

private lemma term_sq {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖term n s‖ ^ 2 = (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-2 * s.re) := by
  rw [term, norm_mul, mul_pow, norm_natCast, norm_exp, ← Real.exp_nat_mul,
    Real.rpow_def_of_pos (by positivity)]
  simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, zero_mul, sub_zero]
  ring_nf

private lemma polyMean {M N : ℕ} {a b x D : ℝ} (p : 0 < N)
    (ha : -8 * (N : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 8 * (N : ℝ)) (hd : 0 ≤ D)
    (h : ∀ n ∈ Ioc M N, (n : ℝ) ^ (-2 * x) * n ≤ D) :
    (∫ t in a..b, ‖∑ n ∈ Ioc M N, term n (line x t)‖ ^ 2) ≤ A * B N * D := by
  have hA := Apos
  let c := fun n => term n x
  have e (t : ℝ) : ∑ n ∈ Ioc M N, term n (line x t) = trig (Ioc M N) c t := by
    refine sum_congr rfl fun n _ => ?_
    unfold c term wave line
    rw [mul_assoc, ← exp_add, ofReal_neg]
    ring_nf
  simp_rw [e]
  have hs (n : ℕ) (hn : n ∈ Ioc M N) : n ∈ Icc 1 N := by
    simp only [mem_Icc, mem_Ioc] at *
    omega
  refine (mean (by positivity) ha hab hb (fun n hn =>
    ⟨(mem_Icc.mp (hs n hn)).1, by exact_mod_cast (mem_Icc.mp (hs n hn)).2⟩) c).trans ?_
  have he : (∑ n ∈ Ioc M N, ‖c n‖ ^ 2) ≤ D * (1 + Real.log N) ^ 4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_divisor_pow_div_le 2 N) hd)
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (show Ioc M N ⊆ Icc 1 N from fun n => hs n) (fun _ _ _ => by positivity))
    intro n hn
    have pn : 0 < n := (mem_Icc.mp (hs n hn)).1
    unfold c
    rw [term_sq pn, ofReal_re, ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (h n hn)
      (sq_nonneg (n.divisors.card : ℝ))]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A * N)).trans
    (le_of_eq (by unfold B; ring))

private lemma mainPoly {N : ℕ} {a b : ℝ} (p : 0 < N)
    (ha : -8 * (N : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 8 * (N : ℝ)) :
    (∫ t in a..b, ‖P N (line (1/2) t)‖ ^ 2) ≤ A * B N := by
  rw [← mul_one (A * B N)]
  apply polyMean p ha hab hb zero_le_one
  intro n hn
  have hp := (mem_Ioc.mp hn).1
  rw [show (-2 : ℝ) * (1/2) = -1 by norm_num, Real.rpow_neg_one, inv_mul_cancel₀
    (by positivity)]

private lemma leftPoly {N : ℕ} {a b : ℝ} (p : 0 < N)
    (ha : -8 * (N : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 8 * (N : ℝ)) :
    (∫ t in a..b, ‖P N (line (-1/2) t)‖ ^ 2) ≤ A * B N * (N : ℝ) ^ 2 := by
  apply polyMean p ha hab hb (sq_nonneg _)
  intro n hn
  rw [show (-2 : ℝ) * (-1/2) = 1 by norm_num, Real.rpow_one, ← sq]
  gcongr
  exact (mem_Ioc.mp hn).2

private lemma block {N : ℕ} {a b : ℝ} (p : 0 < N)
    (ha : -8 * (N : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 8 * (N : ℝ)) :
    (∫ t in a..b, ‖P (4*N) (line (3/2) t) - P N (line (3/2) t)‖ ^ 2) ≤
      A * B (4*N) * (1 / (N : ℝ) ^ 2) := by
  have he (s : ℂ) : P (4*N) s - P N s = ∑ n ∈ Ioc N (4*N), term n s := by
    have e : Ioc 0 (4*N) = Ioc N (4*N) ∪ Ioc 0 N := by
      ext; simp; omega
    have d : Disjoint (Ioc N (4*N)) (Ioc 0 N) := by
      rw [disjoint_left]
      simp; omega
    rw [P, P, e, sum_union d, add_sub_cancel_right]
  simp_rw [he]
  rw [show 4 * (N : ℝ) = ↑(4*N : ℕ) by push_cast; rfl]
  apply polyMean (by omega) (by push_cast; linarith) hab (by push_cast; linarith) (by positivity)
  intro n hn
  have h := (mem_Ioc.mp hn).1
  have pn : 0 < (n : ℝ) := by exact_mod_cast p.trans h
  rw [show (-2 : ℝ) * (3/2) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg pn.le,
    Real.rpow_natCast, inv_mul_eq_div, show (n : ℝ) / n ^ 3 = 1 / (n : ℝ) ^ 2 by field_simp]
  gcongr

private lemma Psum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => term n s) (riemannZeta s ^ 2) := by
  rw [sq]
  have h := (LSeriesHasSum_one hs).convolution (LSeriesHasSum_one hs)
  apply HasSum.congr_fun h
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term]
  simp only [LSeries.term_of_ne_zero hn, LSeries.convolution_def]
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (1 : ℕ → ℂ) i * (1 : ℕ → ℂ) j)]
  simp [term, div_eq_mul_inv, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0),
    ← exp_neg, ofReal_log (Nat.cast_nonneg n)]

private lemma Plim {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => P N s) atTop (𝓝 (riemannZeta s ^ 2)) := by
  have h := (tendsto_add_atTop_iff_nat 1).mpr (Psum hs).tendsto_sum_nat
  have e (N : ℕ) : range (N + 1) = insert 0 (Ioc 0 N) := by
    ext; simp
  refine h.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [e, sum_insert (by simp), show term 0 s = 0 by simp [term], zero_add, P]

private def E (a b : ℝ) (f : ℝ → ℂ) := ∫ t in a..b, ‖f t‖ ^ 2

private lemma combine {a b c d : ℝ} {f g h : ℝ → ℂ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hh : ContinuousOn h (Set.Icc a b))
    (le : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ c * ‖g t‖ + d * ‖h t‖) :
    E a b f ≤ 2 * c ^ 2 * E a b g + 2 * d ^ 2 * E a b h := by
  have hi (w : ℝ) (k : ℝ → ℂ) (hk : ContinuousOn k (Set.Icc a b)) :
      IntervalIntegrable (fun t => 2 * w ^ 2 * ‖k t‖ ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    fun_prop
  unfold E
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi c g hg) (hi d h hh)]
  refine intervalIntegral.integral_mono_on hab
    (ContinuousOn.intervalIntegrable_of_Icc hab (hf.norm.pow 2)) ((hi c g hg).add (hi d h hh))
    fun t ht => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (le t ht) 2).trans
    (by linarith only [sq_nonneg (c * ‖g t‖ - d * ‖h t‖)])

private lemma growth {R : ℝ} (p : 0 < R) (l : 32 ≤ Real.log R) : B (4*R) ≤ 6 * B R := by
  have u := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  have h : (1 + Real.log (4*R)) ^ 4 ≤ ((11/10) * (1 + Real.log R)) ^ 4 := by
    rw [Real.log_mul (by norm_num) p.ne']
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    gcongr; linarith
  unfold B
  linarith only [mul_le_mul_of_nonneg_left h p.le,
    mul_nonneg p.le (show 0 ≤ (1 + Real.log R) ^ 4 by positivity)]

-- Group terms in blocks (N, 4N]. The factor 1/N² in the block estimate absorbs
-- both the growth of B and the factor of two from combining the squared norms.
private lemma finiteTail (k : ℕ) {N : ℕ} {a b : ℝ} (p : 0 < N) (l : 32 ≤ Real.log N)
    (ha : -8 * (N : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 8 * (N : ℝ)) :
    E a b (fun t => P (4^k*N) (line (3/2) t) - P N (line (3/2) t)) ≤
      48 * A * B N / (N : ℝ) ^ 2 := by
  have pa := Apos
  have pb := Bpos (show 0 < (N : ℝ) by positivity)
  induction k generalizing N with
  | zero =>
    simp only [E, pow_zero, one_mul, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, intervalIntegral.integral_zero]
    positivity
  | succ k ih =>
    have H := ih (N := 4*N) (by omega) (l.trans (Real.log_le_log (by positivity)
      (by push_cast; linarith))) (by push_cast; linarith) (by push_cast; linarith)
      (Bpos (by positivity))
    push_cast at H
    rw [pow_succ, mul_assoc]
    have c (i j : ℕ) : ContinuousOn (fun t => P i (line (3/2) t) - P j (line (3/2) t))
        (Set.Icc a b) := by unfold P term line; fun_prop
    refine (combine (c := 1) (d := 1) hab (c _ _) (c (4^k*(4*N)) (4*N)) (c (4*N) N)
      fun t _ => by simp only [one_mul]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ?_
    have g := growth (show 0 < (N : ℝ) by positivity) l
    have H' : E a b (fun t => P (4*N) (line (3/2) t) - P N (line (3/2) t)) ≤
        A * B (4*N) * (1 / (N : ℝ) ^ 2) := block p ha hab hb
    refine (add_le_add (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2 * 1^2))
      (mul_le_mul_of_nonneg_left H' (by norm_num : (0:ℝ) ≤ 2 * 1^2))).trans ?_
    field_simp
    nlinarith

private def W : ℝ := ∑' n : ℕ, ‖term n (3/2)‖

private lemma PW (i : ℕ) (t : ℝ) : ‖P i (line (3/2) t)‖ ≤ W := by
  have h := (Psum (s := (3/2 : ℂ)) (by norm_num)).summable.norm
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_)
    (h.sum_le_tsum (Ioc 0 i) fun _ _ => norm_nonneg _))
  intro n _
  simp only [term, norm_mul, norm_exp, mul_re, neg_re, neg_im, ofReal_im, neg_zero,
    zero_mul, sub_zero, line_re]
  norm_num

private lemma zW (t : ℝ) : ‖riemannZeta (line (3/2) t) ^ 2‖ ≤ W :=
  le_of_tendsto (Plim (by norm_num : 1 < (line (3/2) t).re)).norm
    (Eventually.of_forall fun i => PW i t)

private lemma tail {N : ℕ} {a b : ℝ} (p : 0 < N) (l : 32 ≤ Real.log N)
    (ha : -8 * (N : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 8 * (N : ℝ)) :
    E a b (fun t => riemannZeta (line (3/2) t) ^ 2 - P N (line (3/2) t)) ≤
      48 * A * B N / (N : ℝ) ^ 2 := by
  let F (k : ℕ) (t : ℝ) := ‖P (4^k*N) (line (3/2) t) - P N (line (3/2) t)‖ ^ 2
  have ht : Tendsto (fun k : ℕ => 4^k*N) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right _ p)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ)))
  have bd (k : ℕ) (t : ℝ) : ‖F k t‖ ≤ (W + W) ^ 2 := by
    unfold F
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (PW _ t) (PW _ t))) _
  unfold E
  rw [intervalIntegral.integral_of_le hab]
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence
    (F := F) (fun _ => (W+W)^2) (fun k => (show Continuous (F k) by
      unfold F P term line; fun_prop).aestronglyMeasurable)
    (integrableOn_const (by simp)) (fun k => Eventually.of_forall (bd k))
    (Eventually.of_forall fun t => (((Plim (s := line (3/2) t)
      (by norm_num)).comp ht).sub tendsto_const_nhds).norm.pow 2)) ?_
  exact Eventually.of_forall fun k => by
    simpa only [E, intervalIntegral.integral_of_le hab] using finiteTail k p l ha hab hb

private def Hol (f : ℂ → ℂ) : Prop := ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z

private lemma along {f : ℂ → ℂ} (hf : Hol f) {z : ℂ} {a b : ℝ} (h : 0 < z.im + a) :
    ContinuousOn (fun t : ℝ => f (z + t * I)) (Set.Icc a b) := by
  refine ContinuousOn.comp (f := fun t : ℝ => z + t * I)
    (s := Set.Icc a b) (t := {w : ℂ | 0 < w.im})
    (fun w hw => (hf w hw).continuousAt.continuousWithinAt) (by fun_prop) ?_
  intro t ht
  simp only [Set.mem_ofPred, add_im, mul_I_im, ofReal_re]
  linarith [ht.1]

private lemma alongLine {f : ℂ → ℂ} (hf : Hol f) (x : ℝ) {a b : ℝ} (h : 0 < a) :
    ContinuousOn (fun t => f (line x t)) (Set.Icc a b) :=
  along (z := x) hf (by simpa)

private lemma diffInt {f : ℂ → ℂ} (hf : Hol f) {g : ℝ → ℂ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hab : a ≤ b)
    {z : ℂ} (p : 0 < z.im + a) :
    DifferentiableAt ℂ (fun w => ∫ t in a..b, f (w + t * I) * g t) z := by
  let S := Metric.closedBall z ((z.im + a) / 2)
  have hs : S ∈ 𝓝 z := Metric.closedBall_mem_nhds _ (by linarith)
  have pos (w : ℂ) (hw : w ∈ S) : 0 < w.im + a := by
    have h := Metric.mem_closedBall.mp hw
    rw [dist_eq_norm] at h
    linarith [abs_le.mp ((abs_im_le_norm (w - z)).trans h) |>.1, sub_im w z]
  have df : Hol (deriv f) := by
    have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
    have hd : DifferentiableOn ℂ f {w : ℂ | 0 < w.im} :=
      fun w hw => (hf w hw).differentiableWithinAt
    exact fun w hw => (hd.deriv ho).differentiableAt (ho.mem_nhds hw)
  let D (w : ℂ) (t : ℝ) := deriv f (w + t * I) * g t
  have hc : ContinuousOn (fun q : ℂ × ℝ => D q.1 q.2) (S ×ˢ Set.Icc a b) := by
    refine ContinuousOn.mul ?_ (hg.comp continuous_snd.continuousOn fun q hq => hq.2)
    apply ContinuousOn.comp (t := {w : ℂ | 0 < w.im})
      (show ContinuousOn (deriv f) _ from fun w hw => (df w hw).continuousAt.continuousWithinAt)
      (by fun_prop)
    intro q hq
    simp only [Set.mem_ofPred, add_im, mul_I_im, ofReal_re]
    linarith [pos q.1 hq.1, hq.2.1]
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z ((z.im + a) / 2)).prod isCompact_Icc
    ).exists_bound_of_continuousOn hc
  simp_rw [intervalIntegral.integral_of_le hab]
  have hmem : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), t ∈ Set.Icc a b :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Set.Ioc_subset_Icc_self ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (t : ℝ) => f (w + t * I) * g t) (F' := D) (bound := fun _ => C) hs ?_
    (((along hf p).mul hg).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((((along df p).mul hg).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (hmem.mono fun t ht w hw => hC (w,t) ⟨hw,ht⟩)
    (integrableOn_const (μ := volume) (s := Set.Ioc a b) (by simp)) ?_
    ).2.differentiableAt
  · filter_upwards [hs] with w hw
    exact (((along hf (pos w hw)).mul hg).mono Set.Ioc_subset_Icc_self
      ).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hmem] with t ht
    intro w hw
    have h : 0 < (w + t * I).im := by simp; linarith [pos w hw, ht.1]
    simpa [D, Function.comp_def] using
      (((hf _ h).hasDerivAt.comp w ((hasDerivAt_id' w).add_const (t * I))).mul_const (g t))

private lemma dualBound {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℂ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) (w : ℂ) :
    ‖w * ∫ t in a..b, u t * conj (v t)‖ ≤ (‖w‖ ^ 2 * E a b u + E a b v) / 2 := by
  have i : IntervalIntegrable (fun t => ‖w‖ ^ 2 * ‖u t‖ ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
  have j : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hv.norm.pow 2)
  unfold E
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i j, ← intervalIntegral.integral_div]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab
      (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)) ((i.add j).div_const 2) ?_)
  intro t _
  rw [norm_mul, norm_mul, norm_conj]
  linarith only [sq_nonneg (‖w‖ * ‖u t‖ - ‖v t‖)]

-- Pair each vertical translate with the function on the target line. The maximum
-- modulus principle bounds this integral on a rectangle. A Gaussian suppresses
-- the horizontal edges, leaving the mean square bounds on the two vertical sides.
private lemma interpolation {f : ℂ → ℂ} (hf : Hol f) {R l r a b x D : ℝ}
    (p : 0 < R) (hxa : l ≤ x) (hxb : x ≤ r) (hl : -1 / 2 ≤ l) (hr : r ≤ 3 / 2)
    (ha : 2 * R ≤ a) (hab : a ≤ b) (hb : b ≤ 7 * R) (hd : 8 * R ≤ D)
    (side : ∀ y : ℝ, y = l ∨ y = r → ∀ u v : ℝ, a - R ≤ u → u ≤ v → v ≤ b + R →
      E u v (fun t => f (line y t)) ≤ D)
    (crude : ∀ s : ℂ, l ≤ s.re → s.re ≤ r → R ≤ s.im → s.im ≤ 8 * R →
      ‖f s‖ ≤ Real.exp (R ^ 2)) :
    E a b (fun t => f (line x t)) ≤ Real.exp 8 * D := by
  let v := fun t => f (line x t)
  let w := fun z : ℂ => exp ((z - x) ^ 2)
  let H := fun z : ℂ => w z * ∫ t in a..b, f (z + t * I) * conj (v t)
  let U := Set.Icc l r ×ℂ Set.Icc (-R) R
  have hv : ContinuousOn v (Set.Icc a b) := alongLine hf x (by linarith)
  have hdif (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℂ H z := by
    refine DifferentiableAt.mul (by unfold w; fun_prop) (diffInt hf
      (show ContinuousOn (fun t => conj (v t)) (Set.Icc a b) by fun_prop) hab ?_)
    linarith [hz.2.1]
  have hc : IsCompact U := isCompact_Icc.reProdIm isCompact_Icc
  have hc' : DiffContOnCl ℂ H U := ⟨fun z hz => (hdif z hz).differentiableWithinAt,
    by rw [hc.isClosed.closure_eq]; exact fun z hz => (hdif z hz).continuousAt.continuousWithinAt⟩
  have edge (z : ℂ) (hz : z ∈ frontier U) :
      ‖H z‖ ≤ (Real.exp 8 * D + E a b v) / 2 := by
    have hzu := (frontier_subset_closure (s := U)) hz
    rw [hc.isClosed.closure_eq] at hzu
    obtain ⟨⟨zl,zr⟩,⟨za,zb⟩⟩ := hzu
    have hu := along (a := a) (b := b) (z := z) hf (by linarith)
    refine (dualBound hab hu hv (w z)).trans ?_
    apply div_le_div_of_nonneg_right (add_le_add_left _ _) (by norm_num)
    have hw : ‖w z‖ ^ 2 ≤ Real.exp (8 - 2 * z.im ^ 2) := by
      rw [show w z = exp _ from rfl, norm_exp, ← Real.exp_nat_mul, Real.exp_le_exp]
      simp only [sq, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, Nat.cast_ofNat]
      nlinarith [mul_nonneg (show 0 ≤ 2 - (z.re - x) by linarith)
        (show 0 ≤ 2 + (z.re - x) by linarith)]
    have he : E a b (fun t : ℝ => f (z + t * I)) =
        E (a + z.im) (b + z.im) (fun t => f (line z.re t)) := by
      unfold E
      rw [← intervalIntegral.integral_comp_add_right]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [show line z.re (t + z.im) = z + t * I by
        apply Complex.ext <;> simp [line, add_comm]]
    rw [he]
    simp only [U, frontier_reProdIm, closure_Icc, frontier_Icc (hxa.trans hxb),
      frontier_Icc (show -R ≤ R by linarith), Set.mem_union, mem_reProdIm,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h
    · have e : z.im ^ 2 = R ^ 2 := by rcases h.2 with q | q <;> rw [q]; ring
      rw [e] at hw
      have h' := alongLine (b := b + z.im) hf z.re (show 0 < a + z.im by linarith)
      have h0 : a + z.im ≤ b + z.im := by linarith
      have H' : E (a + z.im) (b + z.im) (fun t => f (line z.re t)) ≤
          D * Real.exp (R ^ 2) ^ 2 := by
        calc
          _ ≤ ∫ _ in a + z.im..b + z.im, Real.exp (R ^ 2) ^ 2 :=
            intervalIntegral.integral_mono_on h0
              (ContinuousOn.intervalIntegrable_of_Icc h0 (h'.norm.pow 2))
              intervalIntegrable_const fun t ht => pow_le_pow_left₀ (norm_nonneg _)
                (crude _ (by simpa) (by simpa) (by rw [line_im]; linarith [ht.1])
                  (by rw [line_im]; linarith [ht.2])) _
          _ ≤ _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; gcongr; linarith
      refine (mul_le_mul_of_nonneg_left H' (sq_nonneg _)).trans ?_
      have : 0 ≤ D := by linarith
      refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ D * Real.exp (R ^ 2) ^ 2)).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
      rw [Nat.cast_ofNat, show 8 - 2 * R ^ 2 + 2 * R ^ 2 = 8 by ring]
      exact le_of_eq (mul_comm _ _)
    · have le := side _ h.1 _ _ (show a - R ≤ a + z.im by linarith)
        (show a + z.im ≤ b + z.im by linarith) (by linarith)
      refine (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_right (hw.trans (Real.exp_le_exp.mpr (by nlinarith)))
        (by linarith)
  have hx : (x : ℂ) ∈ U := by
    exact ⟨by simpa using And.intro hxa hxb, by simp [p.le]⟩
  have key := norm_le_of_forall_mem_frontier_norm_le hc.isBounded hc' edge (subset_closure hx)
  have eq : H x = ↑(E a b v) := by
    unfold H w E
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), exp_zero, one_mul,
      ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← normSq_eq_norm_sq, ← mul_conj]
    rfl
  rw [eq, norm_real, Real.norm_eq_abs] at key
  change E a b v ≤ _
  linarith [le_abs_self (E a b v)]

private def chi (z : ℂ) :=
  2 * (2 * (Real.pi : ℂ)) ^ (-z) * Gamma z * cos (↑Real.pi * z / 2)

private lemma cosBound (z : ℂ) : ‖cos z‖ ≤ Real.cosh z.im := by
  unfold Complex.cos
  rw [norm_div, Complex.norm_two, Real.cosh_eq]
  gcongr
  apply (norm_add_le _ _).trans
  simp [norm_exp, add_comm]

private lemma half {z : ℂ} (hz : z.re = 1 / 2) :
    ‖Gamma z‖ * Real.cosh (Real.pi * z.im / 2) ≤ 2 := by
  have eq : (Real.pi : ℂ) * z = ↑Real.pi / 2 + ↑(Real.pi * z.im) * I := by
    apply Complex.ext <;> simp [hz]; ring
  have g := congrArg norm (Gamma_mul_Gamma_one_sub z)
  have cj : 1 - z = conj z := by apply Complex.ext <;> norm_num [hz]
  rw [cj, Gamma_conj, norm_mul, norm_conj, eq, add_comm, sin_add_pi_div_two,
    cos_mul_I, ← ofReal_cosh, norm_div, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos (Real.cosh_pos _),
    ← sq, eq_div_iff (Real.cosh_pos _).ne'] at g
  have l : Real.cosh (Real.pi * z.im / 2) ^ 2 ≤ Real.cosh (Real.pi * z.im) := by
    linarith [show Real.cosh (Real.pi * z.im) = Real.cosh (Real.pi * z.im / 2) ^ 2 +
        Real.sinh (Real.pi * z.im / 2) ^ 2 by
      rw [← Real.cosh_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)],
      sq_nonneg (Real.sinh (Real.pi * z.im / 2))]
  have u := mul_le_mul_of_nonneg_left l (sq_nonneg ‖Gamma z‖)
  rw [g, ← mul_pow] at u
  nlinarith [Real.pi_le_four]

private lemma chiBound {z : ℂ} (h : -1 / 2 ≤ z.re) :
    ‖chi z‖ ≤ 16 * (‖Gamma z‖ * Real.cosh (Real.pi * z.im / 2)) := by
  have b : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have e := Real.rpow_le_rpow_of_exponent_le b (show (-z).re ≤ 1 by simp; linarith)
  rw [Real.rpow_one] at e
  rw [chi, norm_mul, norm_mul, norm_mul, Complex.norm_two,
    show (2 : ℂ) * Real.pi = ↑(2 * Real.pi : ℝ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos (by positivity), mul_assoc (2 * _)]
  have c := cosBound (↑Real.pi * z / 2)
  simp only [div_ofNat_im, mul_im, ofReal_im, zero_mul, add_zero, ofReal_re] at c
  exact mul_le_mul (by linarith [Real.pi_le_four])
    (mul_le_mul_of_nonneg_left c (norm_nonneg _)) (by positivity) (by norm_num)

private lemma chiRight {R : ℝ} {z : ℂ} (p : 1 ≤ R) (hz : z.re = 3 / 2)
    (ht : |z.im| ≤ 8 * R) : ‖chi z‖ ≤ 288 * R := by
  have h := half (z := z - 1) (by simp [hz]; norm_num)
  simp only [sub_im, one_im, sub_zero] at h
  have h0 : z - 1 ≠ 0 := by
    intro he
    have := congrArg re he
    norm_num [hz] at this
  have n : ‖z - 1‖ ≤ 9 * R := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [hz]
    linarith
  have e := Gamma_add_one (z - 1) h0
  rw [sub_add_cancel] at e
  refine (chiBound (z := z) (by linarith)).trans ?_
  rw [e, norm_mul, mul_assoc ‖z - 1‖]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul n h (by positivity) (by linarith))
    (by norm_num : (0:ℝ) ≤ 16)).trans (le_of_eq (by ring))

private lemma chiLeft {R : ℝ} {z : ℂ} (p : 1 ≤ R) (hz : z.re = -1 / 2)
    (ht : R ≤ |z.im|) : ‖chi z‖ ≤ 32 / R := by
  have h := half (z := z + 1) (by norm_num [hz])
  have u := ht.trans (abs_im_le_norm z)
  have h0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [Gamma_add_one _ h0, norm_mul, add_im, one_im, add_zero] at h
  refine (chiBound hz.ge).trans ?_
  rw [le_div_iff₀ (by linarith)]
  have c := mul_le_mul_of_nonneg_right u
    (show 0 ≤ ‖Gamma z‖ * Real.cosh (Real.pi * z.im / 2) by positivity)
  linarith only [c,h]

private lemma nreal {z : ℂ} (h : z.im ≠ 0) (n : ℕ) : z ≠ -n := by
  intro e
  exact h (by simp [e])

private lemma fe {z : ℂ} (h : z.im ≠ 0) :
    riemannZeta (1 - z) = chi z * riemannZeta z :=
  riemannZeta_one_sub (nreal h) (fun e => h (by simp [e]))

private def Z (z : ℂ) := riemannZeta z ^ 2

private def weight (N : ℕ) (z : ℂ) := exp ((z - 1 / 2) * Real.log N)

-- The weight balances the remainder on the lines of real part -1/2 and 3/2.
private def F (N : ℕ) (z : ℂ) :=
  weight N z * (Z z - P N z - chi (1 - z) ^ 2 * P N (1 - z))

private lemma holZ : Hol Z := by
  intro z hz
  exact (differentiableAt_riemannZeta (show z ≠ 1 by intro e; simp [e] at hz)).pow 2

private lemma holF (N : ℕ) : Hol (F N) := by
  intro z hz
  have hn : (1 - z).im ≠ 0 := by simp [hz.ne']
  have hc : DifferentiableAt ℂ chi (1 - z) := by
    have hΓ := differentiableAt_Gamma _ (nreal hn)
    have hid : DifferentiableAt ℂ (fun u => -u) (1 - z) := by fun_prop
    have hcp := hid.const_cpow (c := 2 * (Real.pi : ℂ))
      (Or.inl (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')))
    unfold chi
    exact (((differentiableAt_const _).mul hcp).mul hΓ).mul (by fun_prop)
  exact (show DifferentiableAt ℂ (weight N) z by unfold weight; fun_prop).mul
    (((holZ z hz).sub (diffP N z)).sub
      (((hc.comp z (by fun_prop : DifferentiableAt ℂ (fun t => 1 - t) z)).pow 2).mul
        ((diffP N _).comp z (by fun_prop : DifferentiableAt ℂ (fun t => 1 - t) z))))

private lemma wt (N : ℕ) (z : ℂ) :
    ‖weight N z‖ = Real.exp ((z.re - 1 / 2) * Real.log N) := by
  simp only [weight, norm_exp, mul_re, sub_re, div_ofNat_re, one_re, ofReal_re,
    ofReal_im, mul_zero, sub_zero]

-- Coarse bounds suffice on the horizontal edges, where the Gaussian decays.
private lemma gammaCompact :
    ∃ M : ℝ, ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 5 / 2 → Real.Gamma x ≤ M := by
  have h : ContinuousOn (fun x : ℝ => Gamma x) (Set.Icc (1 / 2) (5 / 2)) := by
    intro x hx
    refine ((differentiableAt_Gamma _ ?_).continuousAt.comp continuous_ofReal.continuousAt
      ).continuousWithinAt
    intro n e
    have u := congrArg re e
    simp at u
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine ⟨M, fun x hx hy => (le_abs_self _).trans ?_⟩
  simpa [Gamma_ofReal] using hm x ⟨hx,hy⟩

private lemma crudeChi {R : ℝ} (p : 100 ≤ R)
    (g : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 5 / 2 → Real.Gamma x ≤ R)
    {z : ℂ} (h : -1 / 2 ≤ z.re) (k : z.re ≤ 3 / 2) (u : R ≤ |z.im|) (v : |z.im| ≤ 8 * R) :
    ‖chi z‖ ≤ Real.exp (18 * R) := by
  have hz : 1 ≤ ‖z‖ := by linarith [abs_im_le_norm z]
  have h0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hG : ‖Gamma z‖ ≤ R := by
    have t := (norm_Gamma_le_Gamma_re (s := z + 1) (by simp; linarith)).trans
      (g _ (by simp; linarith) (by simp; linarith))
    rw [Gamma_add_one _ h0, norm_mul] at t
    exact (le_mul_of_one_le_left (norm_nonneg _) hz).trans t
  have c : Real.cosh (Real.pi * z.im / 2) ≤ Real.exp (16 * R) := by
    have y : |Real.pi * z.im / 2| ≤ 16 * R := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      nlinarith [Real.pi_le_four, abs_nonneg z.im]
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (abs_le.mp y).2,
      Real.exp_le_exp.mpr (show -(Real.pi * z.im / 2) ≤ 16 * R by linarith [(abs_le.mp y).1])]
  refine (chiBound h).trans ?_
  rw [show 18 * R = R + (R + 16 * R) by ring, Real.exp_add, Real.exp_add]
  have r : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  gcongr <;> linarith

private lemma crudePoly (N : ℕ) (p : 1 ≤ (N : ℝ)) {z : ℂ} (h : -1 / 2 ≤ z.re) :
    ‖P N z‖ ≤ Real.exp (3 * N) := by
  have l : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Ioc 0 N, (N : ℝ) * Real.exp N := by
      apply sum_le_sum
      intro n hn
      obtain ⟨pn,nN⟩ := mem_Ioc.mp hn
      have hc : n.divisors.card ≤ N := by
        simpa using card_le_card (show n.divisors ⊆ Ioc 0 N from
          fun i hi => mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hi, (Nat.divisor_le hi).trans nN⟩)
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast pn
      have lg := Real.log_nonneg hn'
      rw [term, norm_mul, norm_natCast, norm_exp, mul_re, neg_re, ofReal_re, neg_im,
        ofReal_im, neg_zero, zero_mul, sub_zero]
      gcongr
      nlinarith [Real.log_le_self (Nat.cast_nonneg n : (0:ℝ) ≤ n),
        show (n : ℝ) ≤ N by exact_mod_cast nN]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero,
        show 3 * (N : ℝ) = N + (N + (N : ℝ)) by ring, Real.exp_add, Real.exp_add]
      gcongr

private lemma crudeZpos {R : ℝ} (p : 100 ≤ R) {z : ℂ} (h : 1 / 2 ≤ z.re)
    (k : z.re ≤ 3 / 2) (u : R ≤ |z.im|) (v : |z.im| ≤ 8 * R) :
    ‖riemannZeta z‖ ≤ Real.exp (2 * R) := by
  have hh : 1 ≤ ‖z - 1‖ := by
    have a := abs_im_le_norm (z - 1)
    rw [sub_im, one_im, sub_zero] at a
    linarith
  have hn : ‖z‖ ≤ 10 * R := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos (by linarith : 0 < z.re)]
    linarith
  have h1 : z ≠ 1 := fun e => by norm_num [e] at hh
  apply (norm_riemannZeta_le_of_re_pos (by linarith) h1).trans
  have h2 : ‖z‖ / z.re ≤ 20 * R := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : 1 / ‖z - 1‖ ≤ 1 := by rw [div_le_one (by linarith)]; exact hh
  rw [two_mul, Real.exp_add]
  nlinarith [Real.add_one_le_exp R]

private lemma crudeZ {R : ℝ} (p : 100 ≤ R)
    (g : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 5 / 2 → Real.Gamma x ≤ R)
    {z : ℂ} (h : -1 / 2 ≤ z.re) (k : z.re ≤ 3 / 2) (u : R ≤ z.im) (v : z.im ≤ 8 * R) :
    ‖Z z‖ ≤ Real.exp (40 * R) := by
  have t : ‖riemannZeta z‖ ≤ Real.exp (20 * R) := by
    rcases le_total (1 / 2) z.re with a | a
    · exact (crudeZpos p a k (u.trans (le_abs_self _))
        (by rwa [abs_of_pos (by linarith : 0 < z.im)])).trans (Real.exp_le_exp.mpr (by linarith))
    have b : R ≤ |(1 - z).im| := by simpa using u.trans (le_abs_self _)
    have c : |(1 - z).im| ≤ 8 * R := by simpa [abs_of_pos (by linarith : 0 < z.im)] using v
    have d : 1 / 2 ≤ (1 - z).re := by simp; linarith
    have e : (1 - z).re ≤ 3 / 2 := by simp; linarith
    have he := fe (z := 1 - z) (by simp; linarith)
    rw [sub_sub_cancel] at he
    rw [he, norm_mul, show 20 * R = 18 * R + 2 * R by ring, Real.exp_add]
    exact mul_le_mul (crudeChi p g (by linarith) e b c) (crudeZpos p d e b c)
      (norm_nonneg _) (by positivity)
  rw [Z, norm_pow, show 40 * R = (2:ℕ) * (20 * R) by push_cast; ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) t 2

private lemma crudeF {N : ℕ} (p : 100 ≤ (N : ℝ))
    (g : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 5 / 2 → Real.Gamma x ≤ N)
    (z : ℂ) (h : -1 / 2 ≤ z.re) (k : z.re ≤ 3 / 2) (u : (N : ℝ) ≤ z.im)
    (v : z.im ≤ 8 * N) : ‖F N z‖ ≤ Real.exp ((N : ℝ) ^ 2) := by
  have a : 1 ≤ (N : ℝ) := by linarith
  have e := crudeZ p g h k u v
  have c : ‖chi (1 - z)‖ ≤ Real.exp (18 * N) :=
    crudeChi p g (by simp; linarith) (by simp; linarith)
      (by simpa using u.trans (le_abs_self _)) (by simpa [abs_of_pos (by linarith : 0 < z.im)])
  have w : ‖weight N z‖ ≤ Real.exp N := by
    rw [wt, Real.exp_le_exp]
    nlinarith [Real.log_nonneg a, Real.log_le_self (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have d : ‖chi (1 - z) ^ 2 * P N (1 - z)‖ ≤ Real.exp (40 * N) := by
    rw [norm_mul, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) c 2)
      (crudePoly N a (by simp; linarith)) (norm_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_ofNat]
    linarith
  have q := (crudePoly N a h).trans (Real.exp_le_exp.mpr
    (show 3 * (N : ℝ) ≤ 40 * N by linarith))
  rw [F, norm_mul]
  have m := (norm_sub_le (Z z - P N z) (chi (1 - z) ^ 2 * P N (1 - z))).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add e q)) d)
  refine (mul_le_mul w m (norm_nonneg _) (by positivity)).trans ?_
  rw [show ∀ x : ℝ, x + x + x = 3 * x by intro x; ring]
  have r : 3 ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r
    (Real.exp_pos (40 * N)).le) (Real.exp_pos N).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

private lemma flip (x t : ℝ) : 1 - line x t = line (1 - x) (-t) := by
  unfold line
  push_cast
  ring

private lemma revE (a b : ℝ) (f : ℝ → ℂ) : E a b (fun t => f (-t)) = E (-b) (-a) f :=
  intervalIntegral.integral_comp_neg (fun t => ‖f t‖ ^ 2)

private def C₁ := 10 ^ 13 * A + 8

private lemma Bge {R : ℝ} (p : 1 ≤ R) : R ≤ B R := by
  unfold B
  exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith [Real.log_nonneg p]))

private lemma sides {N : ℕ} (p : 100 ≤ (N : ℝ)) (l : 32 ≤ Real.log N)
    (y : ℝ) (hy : y = -1 / 2 ∨ y = 3 / 2) (a b : ℝ)
    (ha : (N : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 8 * N) :
    E a b (fun t => F N (line y t)) ≤ C₁ * B N := by
  have np : 0 < (N : ℝ) := by linarith
  have pn : 0 < N := by exact_mod_cast np
  have hp := Apos
  have pb := Bpos np
  let g := fun t => Z (line (3 / 2) t) - P N (line (3 / 2) t)
  let q := fun t => P N (line (-1 / 2) t)
  have cg : Continuous g := by
    have c : Continuous (fun t => riemannZeta (line (3 / 2) t)) := by
      refine continuous_iff_continuousAt.mpr fun t =>
        (differentiableAt_riemannZeta ?_).continuousAt.comp
          (show ContinuousAt (fun t => line (3 / 2) t) t by unfold line; fun_prop)
      intro e
      have := congrArg re e
      norm_num at this
    unfold g Z
    exact (c.pow 2).sub (by unfold P term line; fun_prop)
  have cq : Continuous q := by unfold q P term line; fun_prop
  have cF := alongLine (b := b) (holF N) y (show 0 < a by linarith)
  have finish (i j : ℝ → ℂ) (ci : Continuous i) (cj : Continuous j)
      (hi : E a b i ≤ 48 * A * B N / (N : ℝ) ^ 2)
      (hj : E a b j ≤ A * B N * (N : ℝ) ^ 2)
      (h : ∀ t ∈ Set.Icc a b, ‖F N (line y t)‖ ≤
        (100000 * N) * ‖i t‖ + (100000 / N) * ‖j t‖) :
      E a b (fun t => F N (line y t)) ≤ C₁ * B N := by
    refine (combine hab cF ci.continuousOn cj.continuousOn h).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤
      2 * (100000 * (N : ℝ)) ^ 2)) (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤
      2 * (100000 / (N : ℝ)) ^ 2))).trans ?_
    unfold C₁
    field_simp
    nlinarith
  rcases hy with rfl | rfl
  · refine finish (fun t => g (-t)) q (by fun_prop) cq ?_
      (leftPoly pn (by linarith) hab hb) ?_
    · rw [revE]
      exact tail pn l (by linarith) (by linarith) (by linarith)
    intro t ht
    have ht1 : (N : ℝ) ≤ t := by linarith [ht.1]
    have ht2 : t ≤ 8 * N := by linarith [ht.2]
    let z := line (3 / 2) (-t)
    have he := fe (z := z) (by simp [z]; linarith)
    rw [flip, show (1:ℝ) - 3 / 2 = -1 / 2 by norm_num, neg_neg] at he
    have u := chiRight (R := N) (z := z) (by linarith) (by simp [z])
      (by simpa [z, abs_of_pos (by linarith : 0 < t)])
    have eq : F N (line (-1 / 2) t) =
        weight N (line (-1 / 2) t) * (chi z ^ 2 * g (-t) - q t) := by
      unfold F g q Z
      rw [he, flip, show (1:ℝ)- -1 / 2 = 3 / 2 by norm_num]
      unfold z
      ring
    rw [eq, norm_mul, wt, line_re, show (-1 / 2:ℝ) - 1 / 2 = -1 by norm_num,
      neg_one_mul, Real.exp_neg, Real.exp_log np]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity :
      0 ≤ (N : ℝ)⁻¹)).trans ?_
    rw [norm_mul, norm_pow, mul_add, ← mul_assoc]
    apply add_le_add <;> apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    · rw [inv_mul_le_iff₀ np]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) u 2]
    · rw [← one_div]; gcongr; norm_num
  · refine finish g (fun t => q (-t)) cg (by fun_prop) (tail pn l (by linarith) hab hb) ?_ ?_
    · rw [revE]
      exact leftPoly pn (by linarith) (by linarith) (by linarith)
    intro t ht
    have ht1 : (N : ℝ) ≤ t := by linarith [ht.1]
    have u := chiLeft (R := N) (z := line (-1 / 2) (-t)) (by linarith) (by simp)
      (by simpa using ht1.trans (le_abs_self _))
    rw [F, norm_mul, wt, line_re, show (3 / 2:ℝ) - 1 / 2 = 1 by norm_num, one_mul,
      Real.exp_log np, flip, show (1:ℝ) - 3 / 2 = -1 / 2 by norm_num]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) np.le).trans ?_
    rw [norm_mul, norm_pow, mul_add, ← mul_assoc (N : ℝ)]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) ≤ 100000 * N) (norm_nonneg _)
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) u 2) np.le).trans ?_
      field_simp
      norm_num

-- Interpolate the remainder first. At the midpoint the two polynomials
-- have the same coefficient energy.
private def C₂ := 2 * (2 * (Real.exp 8 * C₁) + 2 * 1024 ^ 2 * A) + 2 * A

private lemma critical {N : ℕ} (p : 100 ≤ (N : ℝ)) (l : 32 ≤ Real.log N)
    (g : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 5 / 2 → Real.Gamma x ≤ N)
    {a b : ℝ} (ha : 2 * N ≤ a) (hab : a ≤ b) (hb : b ≤ 7 * N) :
    E a b (fun t => Z (line (1 / 2) t)) ≤ C₂ * B N := by
  have np : 0 < (N : ℝ) := by linarith
  have pn : 0 < N := by exact_mod_cast np
  have hp := Apos
  have pb := Bpos np
  have hD : 8 * (N : ℝ) ≤ C₁ * B N := by
    unfold C₁
    nlinarith [Bge (R := N) (by linarith)]
  have rem := interpolation (holF N) np (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) le_rfl le_rfl ha hab hb hD
    (fun y hy u v hu huv hv => sides p l y hy u v (by linarith) huv (by linarith))
    (crudeF p g)
  let q := fun t => P N (line (1 / 2) t)
  let r := fun t => Z (line (1 / 2) t) - q t
  have cz := alongLine (b := b) holZ (1 / 2) (show 0 < a by linarith)
  have cq : Continuous q := by unfold q P term line; fun_prop
  have cr : ContinuousOn r (Set.Icc a b) := cz.sub cq.continuousOn
  have hq : E a b q ≤ A * B N := mainPoly pn (by linarith) hab (by linarith)
  have hr : E a b (fun t => q (-t)) ≤ A * B N := by
    rw [revE]
    exact mainPoly pn (by linarith) (by linarith) (by linarith)
  have t1 : E a b r ≤ 2 * 1 ^ 2 * E a b (fun t => F N (line (1 / 2) t)) +
      2 * 1024 ^ 2 * E a b (fun t => q (-t)) := by
    refine combine hab cr (alongLine (holF N) _ (by linarith)) (by fun_prop) ?_
    intro t _
    let w := line (1 / 2) (-t)
    have h : ‖chi w‖ ≤ 32 := by
      have hw : w.re = 1 / 2 := line_re _ _
      exact (chiBound (z := w) (by linarith)).trans (by linarith [half hw])
    rw [F, norm_mul, wt, line_re, sub_self, zero_mul, Real.exp_zero, one_mul, one_mul,
      flip, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    apply (norm_le_norm_sub_add (r t) (chi w ^ 2 * q (-t))).trans
    apply add_le_add le_rfl
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (chi w)]) (norm_nonneg _)
  have t2 := combine (c := 1) (d := 1) hab cz cr cq.continuousOn
    (fun t _ => by simp only [one_mul]; exact norm_le_norm_sub_add _ _)
  unfold C₂
  linarith only [t2, t1, rem, hq, hr]

private def C₃ := C₂ + 8 * W ^ 2 + 8

private lemma C₂pos : 0 < C₂ := by
  have := Apos
  unfold C₂ C₁
  positivity

private lemma C₃pos : 0 < C₃ := by
  have := C₂pos
  unfold C₃
  positivity

-- A second application to zeta squared gives a constant independent of the line.
private lemma strip {N : ℕ} (p : 100 ≤ (N : ℝ)) (l : 32 ≤ Real.log N)
    (g : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 5 / 2 → Real.Gamma x ≤ N)
    {x : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 1) :
    E (3 * N) (6 * N) (fun t => Z (line x t)) ≤ Real.exp 8 * C₃ * B N := by
  have h := Bge (R := N) (by linarith)
  have h₂ := C₂pos
  have pb : 0 ≤ B N := by linarith
  have hd : 8 * (N : ℝ) ≤ C₃ * B N := by
    unfold C₃
    nlinarith [mul_nonneg (sq_nonneg W) pb]
  rw [mul_assoc]
  refine interpolation holZ (by linarith : 0 < (N : ℝ)) hx (by linarith : x ≤ 3 / 2)
    (by norm_num) le_rfl (by linarith) (by linarith) (by linarith) hd ?_ ?_
  · intro y hy u v hu huv hv
    rcases hy with rfl | rfl
    · refine (critical p l g (by linarith) huv (by linarith)).trans ?_
      unfold C₃
      gcongr
      nlinarith
    · calc
        _ ≤ ∫ _ in u..v, W ^ 2 :=
          intervalIntegral.integral_mono_on huv (ContinuousOn.intervalIntegrable_of_Icc huv
            ((alongLine holZ _ (by linarith)).norm.pow 2)) intervalIntegrable_const
            fun t _ => pow_le_pow_left₀ (norm_nonneg _) (zW t) _
        _ ≤ _ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          unfold C₃
          nlinarith [mul_le_mul_of_nonneg_right (show v - u ≤ 8 * B N by linarith)
            (sq_nonneg W)]
  · intro z h1 h2 h3 h4
    exact (crudeZ p g (by linarith) h2 h3 h4).trans (Real.exp_le_exp.mpr (by nlinarith))

private lemma intZ (x : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => ‖Z (line x t)‖ ^ 2) volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab ((alongLine holZ x ha).norm.pow 2)

private lemma initial (M : ℕ) (hm : 100 ≤ (M : ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 1 →
      E 1 (3 * M) (fun t => Z (line x t)) ≤ K * B M := by
  let U := Set.Icc (1 / 2 : ℝ) 1 ×ℂ Set.Icc 1 (3 * (M : ℝ))
  have hc : IsCompact U := isCompact_Icc.reProdIm isCompact_Icc
  have hz : ContinuousOn Z U := fun z h =>
    (holZ z (lt_of_lt_of_le zero_lt_one h.2.1)).continuousAt.continuousWithinAt
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn hz
  refine ⟨3 * D ^ 2, by positivity, fun x hx hx' => ?_⟩
  have h : (1 : ℝ) ≤ 3 * M := by linarith
  calc
    _ ≤ ∫ _ in (1 : ℝ)..3 * M, D ^ 2 :=
      intervalIntegral.integral_mono_on h (intZ x zero_lt_one h) intervalIntegrable_const
        fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hD _ (by
          simp only [U, mem_reProdIm, line_re, line_im]
          exact ⟨⟨hx, hx'⟩, ht⟩)) _
    _ ≤ _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right (Bge (R := M) (by linarith)) (sq_nonneg D)]

private lemma doubleB {R : ℝ} (h : 1 ≤ R) : 2 * B R ≤ B (2 * R) := by
  unfold B
  rw [← mul_assoc]
  have := Real.log_nonneg h
  have hp : 0 < R := by linarith
  gcongr
  linarith

-- Double the height at each step, adding the strip estimate on [3N, 6N].
private lemma dyadic {M : ℕ} {K : ℝ} (p : 100 ≤ (M : ℝ)) (l : 32 ≤ Real.log M)
    (g : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 5 / 2 → Real.Gamma x ≤ M)
    (hk : Real.exp 8 * C₃ ≤ K) {x : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 1)
    (h : E 1 (3 * M) (fun t => Z (line x t)) ≤ K * B M) (j : ℕ) :
    E 1 (3 * (↑(2 ^ j * M : ℕ) : ℝ)) (fun t => Z (line x t)) ≤
      K * B ↑(2 ^ j * M : ℕ) := by
  have hK : 0 ≤ K := (mul_pos (Real.exp_pos _) C₃pos).le.trans hk
  induction j with
  | zero => simpa using h
  | succ j ih =>
    let N := 2 ^ j * M
    have hMN : (M : ℝ) ≤ N := by
      exact_mod_cast Nat.le_mul_of_pos_left M (by positivity : 0 < (2 : ℕ) ^ j)
    have pn := p.trans hMN
    have hn : 0 < (N : ℝ) := by linarith
    have u := strip pn (l.trans (Real.log_le_log (by linarith) hMN))
      (fun y hy hy' => (g y hy hy').trans hMN) hx hx'
    rw [pow_succ', mul_assoc (2 : ℕ)]
    change E 1 (3 * (↑(2 * N : ℕ) : ℝ)) _ ≤ K * B ↑(2 * N : ℕ)
    rw [Nat.cast_mul, Nat.cast_ofNat, show 3 * (2 * (N : ℝ)) = 6 * N by ring]
    unfold E
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intZ x zero_lt_one (by linarith : (1 : ℝ) ≤ 3 * N)) (intZ x (by linarith) (by linarith))]
    refine (add_le_add ih (u.trans (mul_le_mul_of_nonneg_right hk (Bpos hn)))).trans ?_
    rw [← two_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (doubleB (by linarith)) hK

end ZetaMoment

open ZetaMoment in
/-- **Uniform fourth-moment bound for the Riemann zeta function.** There are real constants $C$
and $T_0$ such that for every real $\sigma$ with $1/2 \le \sigma \le 1$ and every real
$T \ge T_0$,
$$\int_1^T |\zeta(\sigma + it)|^4 \, dt \le C T (\log T)^4.$$

Source: Kampamolla Venkatasubbareddy and Ayyadurai Sankaranarayanan, *On the
Distribution of the Restricted Sequence of Integers 2^{ω(n)}*, INTEGERS 24
(2024), Article A110, Lemma 4 (`integers-2024-A110-lem-4`). -/
public theorem zeta_fourth_moment_le_uniform :
    ∃ C T₀ : ℝ, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ T : ℝ, T₀ ≤ T →
      ∫ t in (1 : ℝ)..T, ‖riemannZeta (σ + t * I)‖ ^ 4 ≤ C * T * Real.log T ^ 4
    := by
  obtain ⟨D, hD⟩ := gammaCompact
  obtain ⟨M, hm⟩ := exists_nat_gt (max 100 (max (Real.exp 32) D))
  have p : 100 ≤ (M : ℝ) := (le_max_left _ _).trans hm.le
  have p' : 0 < (M : ℝ) := by linarith
  have h := (le_max_right _ _).trans hm.le
  have l := (Real.le_log_iff_exp_le p').mpr ((le_max_left _ _).trans h)
  obtain ⟨K, hk, hi⟩ := initial M p
  let C := K + Real.exp 8 * C₃
  have hC : 0 ≤ C := add_nonneg hk (mul_pos (Real.exp_pos _) C₃pos).le
  refine ⟨16 * C, M, ?_⟩
  intro σ hσ hσ' T hT
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div p').mpr hT)
    (show (1 : ℝ) < 2 by norm_num)
  let N := 2 ^ j * M
  have hN : (N : ℝ) = 2 ^ j * (M : ℝ) := by simp [N]
  have hNT : (N : ℝ) ≤ T := hN.le.trans ((le_div_iff₀ p').mp hj)
  have hTN : T ≤ 3 * N := by
    rw [div_lt_iff₀ p', pow_succ] at hj'
    rw [hN]
    nlinarith [show 0 ≤ (2 : ℝ) ^ j * M by positivity]
  have hMN : (M : ℝ) ≤ N := by
    exact_mod_cast Nat.le_mul_of_pos_left M (by positivity : 0 < (2 : ℕ) ^ j)
  have b : E 1 (3 * N) (fun t => Z (line σ t)) ≤ C * B N := by
    have e : 0 < Real.exp 8 * C₃ := mul_pos (Real.exp_pos _) C₃pos
    exact dyadic p l (fun x hx hx' => (hD x hx hx').trans ((le_max_right _ _).trans h))
      (by unfold C; linarith) hσ hσ' ((hi σ hσ hσ').trans
        (mul_le_mul_of_nonneg_right (by unfold C; linarith) (Bpos p'))) j
  have ht : (1 : ℝ) ≤ T := by linarith
  have ln := l.trans (Real.log_le_log p' hMN)
  have lt := Real.log_le_log (p'.trans_le hMN) hNT
  calc
    _ = E 1 T (fun t => Z (line σ t)) := by
      unfold E Z line
      simp only [norm_pow, ← pow_mul]
    _ ≤ E 1 (3 * N) (fun t => Z (line σ t)) :=
      intervalIntegral.integral_mono_interval le_rfl ht hTN
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (intZ σ zero_lt_one (ht.trans hTN))
    _ ≤ C * B N := b
    _ ≤ C * (T * (2 * Real.log T) ^ 4) := by
      unfold B
      have : 0 ≤ Real.log N := by linarith
      gcongr
      linarith
    _ = _ := by ring

end

end MetaMathlibExt
