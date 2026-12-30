/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.SpecialFunctions.Gamma.StripUpperBound
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.LSeries.RiemannZetaGrowthBounds
import MathlibExt.NumberTheory.LSeries.RiemannZetaLogDeriv
import MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion

/-!
# A weighted fourth moment of the Riemann zeta function

On a rectangle between the critical line and `Re s = 3/2`, approximate `ζ²` by
its divisor polynomial `P`. Rotate the error by the factor `R` in the functional
equation. Since `Rζ²` is real on the critical line, the real part of `(R(ζ²-P))²`
controls `|ζ|⁴` up to a multiple of `|P|²` there. Shifting the integral therefore
reduces the fourth moment to mean squares of Dirichlet polynomials. A logarithmic
bound for `1/ζ` on `Re s = 1` supplies the last power of the logarithm.
-/

noncomputable section

namespace MetaMathlibExt

/-! ## Mean squares for the fourth moment of zeta

As in `MathlibExt.NumberTheory.DirichletPolynomial.MeanSquare`, expand the square
and sum by rows. A second interval average gives two powers of the reciprocal
frequency gap, avoiding a logarithmic loss when the length equals the height.
-/

namespace ZetaMoment

open Finset MeasureTheory Complex
open scoped ComplexConjugate

private def phase (y t : ℝ) := Complex.exp ((y : ℂ) * I * t)

private lemma phase_bound {a b y : ℝ} (hy : y ≠ 0) :
    ‖∫ t in a..b, phase y t‖ ≤ 2 / |y| := by
  unfold phase
  rw [integral_exp_mul_complex (mul_ne_zero (ofReal_ne_zero.mpr hy) I_ne_zero),
    norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
  simp [norm_exp, mul_re]; norm_num

private def majorant (k : ℤ) : ℝ := (if k = 0 then 4 else 0) + 4 * (1 / (k : ℝ) ^ 2)

private lemma majorant_nn (k : ℤ) : 0 ≤ majorant k := by
  unfold majorant
  split <;> positivity

private lemma majorant_sum : Summable majorant := by
  exact (hasSum_ite_eq (0 : ℤ) (4 : ℝ)).summable.add
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left 4)

private def kernel (K : ℝ) (y : ℝ) : ℂ :=
  (∫ v in -K..3 * K, phase y v) * (∫ u in (0 : ℝ)..K, phase y u)

private lemma spacing {K : ℝ} {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hn : (n : ℝ) ≤ K) :
    2 / |Real.log n - Real.log m| ≤ 2 * K / ((n : ℝ) - m) := by
  have h0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have h1 : (m : ℝ) < n := by exact_mod_cast hmn
  have h2 := h0.trans h1
  have h := Real.log_le_sub_one_of_pos (div_pos h0 h2)
  rw [Real.log_div h0.ne' h2.ne'] at h
  have hl := sub_pos.mpr (Real.log_lt_log h0 h1)
  rw [abs_of_pos hl, div_le_div_iff₀ hl (sub_pos.mpr h1)]
  have he := mul_le_mul_of_nonneg_right h h2.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h2.ne'] at he
  linarith [mul_le_mul_of_nonneg_right hn hl.le]

private lemma kernel_bound {K : ℝ} (hK : 0 < K) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmK : (m : ℝ) ≤ K) (hnK : (n : ℝ) ≤ K) :
    ‖kernel K (Real.log n - Real.log m)‖ ≤ K ^ 2 * majorant (n - m) := by
  by_cases he : n = m
  · subst n
    suffices 4 * K * K ≤ K ^ 2 * 4 by
      simpa [kernel, phase, majorant, Real.norm_eq_abs, abs_of_pos hK,
        show 3 * K - -K = 4 * K by ring] using this
    exact le_of_eq (by ring)
  have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
  have hd : Real.log n - Real.log m ≠ 0 := sub_ne_zero.mpr
    (Real.log_injOn_pos.ne (Set.mem_Ioi.mpr (by exact_mod_cast hn))
      (Set.mem_Ioi.mpr (by exact_mod_cast hm)) (by exact_mod_cast he))
  rw [kernel, norm_mul, majorant, ite_eq_right hne, zero_add, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast]
  refine (mul_le_mul (phase_bound hd) (phase_bound hd) (norm_nonneg _) (by positivity)).trans ?_
  rw [← sq, one_div, ← inv_pow]
  rcases lt_or_gt_of_ne he with h | h
  · rw [abs_sub_comm, ← neg_sub (m : ℝ) (n : ℝ), inv_neg, neg_sq]
    exact (pow_le_pow_left₀ (by positivity) (spacing hn h hmK) 2).trans_eq (by ring)
  · exact (pow_le_pow_left₀ (by positivity) (spacing hm h hnK) 2).trans_eq (by ring)

private lemma row_bound (S : Finset ℕ) (c : ℕ → ℂ) :
    ∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖ * majorant (n - m) ≤
      (∑' k, majorant k) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  let r (m n : ℕ) := ‖c m‖ ^ 2 * majorant (n - m)
  have hr : ∑ m ∈ S, ∑ n ∈ S, r m n ≤ (∑' k, majorant k) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun m _ => ?_
    dsimp [r]
    rw [← Finset.mul_sum, mul_comm _ (‖c m‖ ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hi : Set.InjOn (fun n : ℕ => (n : ℤ) - m) S := by
      intro i _ j _ h
      dsimp at h
      omega
    rw [← Finset.sum_image hi]
    exact majorant_sum.sum_le_tsum _ fun i _ => majorant_nn i
  have hp (m n : ℕ) : 2 * (‖c m‖ * ‖c n‖ * majorant (n - m)) ≤ r m n + r n m := by
    have hs : majorant (m - n) = majorant (n - m) := by
      rw [← neg_sub (n : ℤ) (m : ℤ)]
      simp only [majorant, neg_eq_zero, Int.cast_neg, neg_sq]
    dsimp [r]
    rw [hs]
    linarith only [mul_nonneg (sq_nonneg (‖c m‖ - ‖c n‖)) (majorant_nn (n - m))]
  have h := sum_le_sum (s := S) fun m _ => sum_le_sum (s := S) fun n _ => hp m n
  simp only [← Finset.mul_sum, sum_add_distrib] at h
  rw [show (∑ m ∈ S, ∑ n ∈ S, r n m) = ∑ n ∈ S, ∑ m ∈ S, r n m from sum_comm] at h
  linarith only [hr, h]

private def poly (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, c n * phase (-Real.log n) t

private def pair (c : ℕ → ℂ) (m n : ℕ) (t : ℝ) : ℂ :=
  c m * conj (c n) * phase (Real.log n - Real.log m) t

private lemma expand (S : Finset ℕ) (c : ℕ → ℂ) (v u : ℝ) :
    ((‖poly S c (v + u)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, pair c m n v * phase (Real.log n - Real.log m) u := by
  rw [← normSq_eq_norm_sq, ← mul_conj, poly, map_sum, sum_mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  unfold pair phase
  rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, conj_ofReal,
    conj_ofReal, conj_I, mul_mul_mul_comm, ← Complex.exp_add, mul_assoc (c m * _),
    ← Complex.exp_add]
  push_cast
  congr 2
  ring

private lemma average (S : Finset ℕ) (c : ℕ → ℂ) (K : ℝ) (u : ℝ) :
    ((∫ v in -K..3 * K, ‖poly S c (v + u)‖ ^ 2 : ℝ) : ℂ) =
    ∑ m ∈ S, ∑ n ∈ S, (∫ v in -K..3 * K, pair c m n v) *
      phase (Real.log n - Real.log m) u := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_mul_const]
    · intro n _; apply Continuous.intervalIntegrable; unfold pair phase; fun_prop
  · intro m _; apply Continuous.intervalIntegrable; unfold pair phase; fun_prop

private lemma mean_square {K : ℝ} (hK : 0 < K) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ K) (c : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..3 * K, ‖poly S c t‖ ^ 2) ≤
      (∑' k, majorant k) * K * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  let f (t : ℝ) := ‖poly S c t‖ ^ 2
  let g (u : ℝ) := ∫ v in -K..3 * K, f (v + u)
  have hf : Continuous f := by unfold f poly phase; fun_prop
  have hg : Continuous g := by
    have h : Continuous fun u => (g u : ℂ) := by
      dsimp [g, f]
      simp_rw [average]
      unfold phase
      fun_prop
    exact Complex.continuous_re.comp h
  have hl : K * (∫ t in (0 : ℝ)..3 * K, f t) ≤ ∫ u in (0 : ℝ)..K, g u := by
    have hs (u : ℝ) (hu : u ∈ Set.Icc 0 K) : (∫ t in (0 : ℝ)..3 * K, f t) ≤ g u := by
      unfold g
      rw [intervalIntegral.integral_comp_add_right f]
      exact intervalIntegral.integral_mono_interval (by linarith [hu.2]) (by positivity)
        (by linarith [hu.1]) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (hf.intervalIntegrable _ _)
    simpa using intervalIntegral.integral_mono_on (μ := volume) hK.le intervalIntegrable_const
      (hg.intervalIntegrable 0 K) hs
  have he : (↑(∫ u in (0 : ℝ)..K, g u) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, c m * conj (c n) * kernel K (Real.log n - Real.log m) := by
    rw [← intervalIntegral.integral_ofReal]
    dsimp [g, f]
    simp_rw [average]
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun n _ => ?_
        rw [intervalIntegral.integral_const_mul]
        unfold pair kernel
        rw [intervalIntegral.integral_const_mul, mul_assoc]
      · intro n _; apply Continuous.intervalIntegrable; unfold phase; fun_prop
    · intro m _; apply Continuous.intervalIntegrable; unfold phase; fun_prop
  apply le_of_mul_le_mul_left _ hK
  refine hl.trans ((Complex.re_le_norm (↑(∫ u in (0 : ℝ)..K, g u))).trans ?_)
  rw [he]
  calc
    _ ≤ K ^ 2 * ∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖ * majorant (n - m) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      rw [norm_mul, norm_mul, norm_conj]
      exact (mul_le_mul_of_nonneg_left (kernel_bound hK (hS m hm).1 (hS n hn).1
        (hS m hm).2 (hS n hn).2) (by positivity : 0 ≤ ‖c m‖ * ‖c n‖)).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (row_bound S c) (sq_nonneg K)).trans_eq (by ring)

open Filter Topology

private def coeff (n : ℕ) : ℂ := n.divisors.card

private def block (a b : ℕ) (s : ℂ) := ∑ n ∈ Ioc a b, LSeries.term coeff s n

private lemma block_diff (a b : ℕ) : Differentiable ℂ (block a b) := by
  unfold block
  refine Differentiable.fun_sum fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Ioc.mp hn).1; omega)
  simp only [LSeries.term_def₀ (show coeff 0 = 0 by simp [coeff]), cpow_def_of_ne_zero hn0]
  fun_prop

private lemma block_line (a b : ℕ) (x t : ℝ) :
    block a b (x + t * I) = poly (Ioc a b) (LSeries.term coeff x) t := by
  refine sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Ioc.mp hn).1; omega)
  unfold phase
  simp only [LSeries.term_def₀ (show coeff 0 = 0 by simp [coeff]), cpow_def_of_ne_zero hn0,
    ofReal_neg, ofReal_log (Nat.cast_nonneg _), ofReal_natCast]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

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

private def B := ∑' k, majorant k

private lemma B_nn : 0 ≤ B := tsum_nonneg majorant_nn

private lemma block_mean {a b : ℕ} (hb : 0 < b) {x D U : ℝ} (hD : 0 ≤ D)
    (hd : ∀ n ∈ Ioc a b, (n : ℝ) ≤ D * (n : ℝ) ^ (x * 2))
    (hU : 0 ≤ U) (hu : U ≤ 3 * b) :
    (∫ t in (0 : ℝ)..U, ‖block a b (x + t * I)‖ ^ 2) ≤
      B * b * (D * (1 + Real.log b) ^ 4) := by
  simp_rw [block_line]
  refine (intervalIntegral.integral_mono_interval le_rfl hU hu
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) ?_).trans ?_
  · apply Continuous.intervalIntegrable; unfold poly phase; fun_prop
  have hS (n : ℕ) (hn : n ∈ Ioc a b) : 0 < n ∧ (n : ℝ) ≤ b :=
    ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hn).1, by exact_mod_cast (mem_Ioc.mp hn).2⟩
  exact (mean_square (by exact_mod_cast hb) _ hS _).trans
    (mul_le_mul_of_nonneg_left (energy hD hd) (mul_nonneg B_nn (by positivity)))

private lemma block_sup (b : ℕ) (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖block 0 b s‖ ^ 2 ≤ b * (1 + Real.log b) ^ 4 := by
  have he := energy (a := 0) (b := b) (x := s.re) (D := 1) zero_le_one (by
    intro n hn
    rw [one_mul]
    exact Real.self_le_rpow_of_one_le (by exact_mod_cast (mem_Ioc.mp hn).1) (by linarith))
  have hc := sum_mul_sq_le_sq_mul_sq (Ioc 0 b) (fun _ => (1 : ℝ))
    (fun n => ‖LSeries.term coeff s n‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, Nat.card_Ioc, tsub_zero, mul_one] at hc
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hc.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [LSeries.norm_term_eq, ofReal_re, one_mul] using he

private lemma log_step {M : ℕ} (hM : 0 < M) (hL : 20 ≤ 1 + Real.log M) :
    (1 + Real.log (↑(2 * M : ℕ))) ^ 4 ≤ 4 / 3 * (1 + Real.log M) ^ 4 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  push_cast
  rw [Real.log_mul (by norm_num) hm.ne']
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have ha := Real.log_nonneg (show 1 ≤ (M : ℝ) by exact_mod_cast hM)
  calc
    _ ≤ (21 / 20 * (1 + Real.log M)) ^ 4 := by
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
      3 * B * (1 + Real.log M) ^ 4 / M := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hb := B_nn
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
    _ ≤ B * (2 * M) * (1 / (M : ℝ) ^ 2 * (4 / 3 * (1 + Real.log M) ^ 4)) := by gcongr
    _ = (8 / 3) * B * (1 + Real.log M) ^ 4 / M := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

-- The next shell costs at most two thirds of the current bound. In the squared
-- triangle inequality the factor 6/5 on the remaining tail preserves this saving.
private lemma finite_tail (J : ℕ) {U : ℝ} (hU : 0 ≤ U) {M : ℕ}
    (hM : 0 < M) (hL : 20 ≤ 1 + Real.log M) (hu : U ≤ 3 * M) :
    (∫ t in (0 : ℝ)..U, ‖block M (2 ^ J * M) (vline t)‖ ^ 2) ≤
      90 * B * (1 + Real.log M) ^ 4 / M := by
  have hb := B_nn
  induction J generalizing M with
  | zero =>
    simpa [block] using (show (0 : ℝ) ≤ 90 * B * (1 + Real.log M) ^ 4 / M by positivity)
  | succ J ih =>
    have hm : 0 < (M : ℝ) := by exact_mod_cast hM
    have h2 : (M : ℝ) ≤ ↑(2 * M : ℕ) := by push_cast; linarith
    have h := ih (M := 2 * M) (by omega) (by linarith [Real.log_le_log hm h2]) (by linarith)
    have hs := log_step hM hL
    have hh : (∫ t in (0 : ℝ)..U, ‖block (2 * M) (2 ^ J * (2 * M)) (vline t)‖ ^ 2) ≤
        60 * B * (1 + Real.log M) ^ 4 / M := by
      refine h.trans ?_
      calc
        _ ≤ 90 * B * (4 / 3 * (1 + Real.log M) ^ 4) / ↑(2 * M : ℕ) := by gcongr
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
      90 * B * (1 + Real.log M) ^ 4 / M := by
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
        (∀ s : ℂ, 1 / 2 ≤ s.re → ‖P s‖ ^ 2 ≤ N * (1 + Real.log N) ^ 4) ∧
        (∫ t in (0 : ℝ)..2 * N, ‖P (1 / 2 + t * I)‖ ^ 2) ≤ C * N * (1 + Real.log N) ^ 4 ∧
        (∫ t in (0 : ℝ)..2 * N, ‖riemannZeta (3 / 2 + t * I) ^ 2 - P (3 / 2 + t * I)‖ ^ 2) ≤
          C * (1 + Real.log N) ^ 4 / N := by
  have hb := B_nn
  refine ⟨90 * B, by positivity, fun N hn hl =>
    ⟨block 0 N, block_diff _ _, block_sup N, ?_, tail hn hl⟩⟩
  have hd (n : ℕ) (_ : n ∈ Ioc 0 N) : (n : ℝ) ≤ 1 * (n : ℝ) ^ ((1 / 2 : ℝ) * 2) := by
    norm_num
  have h := block_mean hn zero_le_one hd (U := 2 * N) (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) N])
  push_cast at h
  rw [one_mul] at h
  exact h.trans (by gcongr; linarith)

end ZetaMoment

/-! ## The fourth moment on the critical line

Multiply the error in approximating `ζ²` by its phase factor and shift the square,
not the absolute square. On the critical line the main term after the rotation is
real, so the real part of the square suffices for a lower bound.
-/

namespace ZetaMoment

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
private theorem fourth_moment : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 10 ≤ (N : ℝ) → 20 ≤ 1 + Real.log N →
    (∫ t in (10 : ℝ)..N, ‖riemannZeta (1 / 2 + t * I)‖ ^ 4) ≤ C * N * (1 + Real.log N) ^ 4 := by
  obtain ⟨C, hC, h⟩ := exists_approximation
  obtain ⟨A, hA, m, hh⟩ := horizontal
  refine ⟨2 * (2 * A + 16 * 3 ^ m * C) + 2 * 2 ^ m * C, by positivity, fun N hn hl => ?_⟩
  obtain ⟨P, hp, hs, hc, ht⟩ := h N (by exact_mod_cast (show (0 : ℝ) < N by linarith)) hl
  have he : 1 ≤ N * (1 + Real.log N) ^ 4 := one_le_mul_of_one_le_of_one_le
    (by linarith) (one_le_pow₀ (by linarith))
  have hb := hh N _ P hn he hs
  have hf := rect hn (integrand N m P) (fun _ h => diff_integrand hp h)
    (hb 10 (.inl rfl)) (hb _ (.inr rfl)) (right_bound hn m P hp ht)
  exact (left_integral hn m P hp hf hc).trans_eq (by ring)

end ZetaMoment

/-! ## The reciprocal of zeta on `Re s = 1`

Compare the logarithms of the moduli at a center in the half-plane of absolute
convergence and a point just to its left. For each nearby zero, the change is
controlled by its contribution to the logarithmic derivative at the center.
-/

namespace ZetaMoment

open Filter Complex Metric Topology Set

private lemma zero_free {c : ℂ} {h M : ℝ} (hh : 0 < h) (hu : h ≤ 1 / 16) (hM : 0 < M)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball c (1 / 8)))
    (hz : ∀ z ∈ ball c (1 / 8), f z ≠ 0)
    (hb : ∀ z ∈ ball c (1 / 8), ‖f z‖ ≤ Real.exp M * ‖f c‖) :
    Real.log ‖f c‖ - Real.log ‖f (c - h)‖ ≤ 4 * h * (logDeriv f c).re + 160 * h * M := by
  have hc : c ∈ ball c (1 / 8) := mem_ball_self (by norm_num)
  have hd : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c (1 / 8)) :=
    (hf.deriv isOpen_ball).div hf hz
  obtain ⟨L, hL⟩ := hd.isExactOn_ball
  let H (z : ℂ) := L z - L c
  have hH (z : ℂ) (h : z ∈ ball c (1 / 8)) : HasDerivAt H (deriv f z / f z) z :=
    (hL z h).sub_const _
  have hHd : DifferentiableOn ℂ H (ball c (1 / 8)) :=
    fun z h => (hH z h).differentiableAt.differentiableWithinAt
  have he (z : ℂ) (h : z ∈ ball c (1 / 8)) : ‖f z‖ = Real.exp (H z).re * ‖f c‖ := by
    let g (z : ℂ) := f z * Complex.exp (-H z)
    have hg (w : ℂ) (hw : w ∈ ball c (1 / 8)) : HasDerivAt g 0 w := by
      have hw' := hz w hw
      have hfw := (hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      convert hfw.mul ((hH w hw).neg.cexp) using 1
      field_simp
      ring
    have hg' : DifferentiableOn ℂ g (ball c (1 / 8)) :=
      fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
    have e := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c (1 / 8)).isPreconnected
      hg' (fun w hw => (hg w hw).deriv) h hc
    have e' : f z / Complex.exp (H z) = f c := by
      simpa only [g, Complex.exp_neg, show H c = 0 by simp [H], Complex.exp_zero,
        inv_one, mul_one, div_eq_mul_inv] using e
    rw [(div_eq_iff (Complex.exp_ne_zero _)).mp e', norm_mul, norm_exp, mul_comm]
  have hbound (z : ℂ) (hz' : ‖z - c‖ ≤ 1 / 16) : ‖H z‖ ≤ 32 * M * ‖z - c‖ := by
    have hmaps : MapsTo (fun w : ℂ => c + w) (ball 0 (1 / 8)) (ball c (1 / 8)) := by
      intro w hw; simpa [mem_ball, dist_eq] using hw
    have hh' := hHd.comp ((differentiable_const c).add differentiable_id).differentiableOn hmaps
    have hr : MapsTo (H ∘ (fun w : ℂ => c + w)) (ball 0 (1 / 8)) {w | w.re ≤ M} := by
      intro w hw
      have hl := hb _ (hmaps hw)
      rw [he _ (hmaps hw)] at hl
      exact Real.exp_le_exp.mp (le_of_mul_le_mul_right hl (norm_pos_iff.mpr (hz c hc)))
    have hmem : z - c ∈ ball (0 : ℂ) (1 / 8) := mem_ball_zero_iff.mpr (by linarith)
    have hg := borelCaratheodory_zero hM hh' hr (by norm_num) hmem (by simp [H])
    simp only [Function.comp_apply, Pi.add_apply, id_eq, add_sub_cancel] at hg
    refine hg.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_nonneg (by positivity : 0 ≤ M * ‖z - c‖) (sub_nonneg.mpr hz')]
  have hsub : closedBall c (1 / 16) ⊆ ball c (1 / 8) := closedBall_subset_ball (by norm_num)
  have hd' : ‖deriv H c‖ ≤ 32 * M := by
    have hs (z : ℂ) (h : z ∈ sphere c (1 / 16)) : ‖H z‖ ≤ 32 * M * (1 / 16) := by
      rw [mem_sphere, dist_eq] at h
      exact (hbound z h.le).trans_eq (by rw [h])
    exact (norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      (hHd.diffContOnCl_ball hsub) hs).trans_eq (by ring)
  rw [(hH c hc).deriv] at hd'
  have hl := (abs_le.mp ((abs_re_le_norm _).trans hd')).1
  have hx : ‖c - h - c‖ = h := by rw [sub_right_comm, sub_self, zero_sub, norm_neg,
    Complex.norm_of_nonneg hh.le]
  have hz' := hbound (c - h) (hx.trans_le hu)
  rw [hx] at hz'
  have he' := he (c - h) (hsub (mem_closedBall.mpr (by rw [dist_eq, hx]; exact hu)))
  rw [he', Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr (hz c hc)),
    Real.log_exp, logDeriv_apply]
  linarith [(abs_le.mp ((abs_re_le_norm _).trans hz')).1, mul_le_mul_of_nonneg_left hl hh.le]

private lemma zero_effect {x : ℂ} {h : ℝ} (hh : 0 < h) (hx : 2 * h ≤ x.re) :
    Real.log ‖x‖ - Real.log ‖x - h‖ ≤ 4 * h * x⁻¹.re := by
  have hx0 : x ≠ 0 := by intro he; rw [he, zero_re] at hx; linarith
  have hy0 : x - h ≠ 0 := by
    intro he; have := congrArg re he; rw [sub_re, ofReal_re, zero_re] at this; linarith
  have hp := norm_pos_iff.mpr hx0
  have hq := norm_pos_iff.mpr hy0
  have hs : ‖x‖ ^ 2 ≤ 4 * ‖x - h‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, sub_re,
      ofReal_re, sub_im, ofReal_im]
    nlinarith [sq_nonneg x.im, mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ 3 * x.re - 2 * h)]
  have hd : ‖x‖ ^ 2 - ‖x - h‖ ^ 2 ≤ 2 * h * x.re := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, sub_re,
      ofReal_re, sub_im, ofReal_im]
    nlinarith [sq_nonneg h]
  have hl := Real.log_le_sub_one_of_pos (div_pos (pow_pos hp 2) (pow_pos hq 2))
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_ofNat] at hl
  rw [Complex.inv_re, normSq_eq_norm_sq]
  have hpos : 0 < x.re := by linarith
  have hu : ‖x‖ ^ 2 / ‖x - h‖ ^ 2 - 1 ≤ 8 * h * (x.re / ‖x‖ ^ 2) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2 * h * x.re)]
  linarith

private lemma remove_zero {c ρ : ℂ} {A : ℝ} (hA : 0 ≤ A)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall c (1 / 2)))
    (hb : ∀ z ∈ closedBall c (1 / 2), ‖f z‖ ≤ A * ‖f c‖)
    (hr : ρ ∈ ball c (1 / 8)) (hz : f ρ = 0) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall c (1 / 2)) ∧
    ∀ z ∈ closedBall c (1 / 2), ‖dslope f ρ z‖ ≤ A / 2 * ‖dslope f ρ c‖ := by
  have hρ : ρ ∈ ball c (1 / 2) := ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2) hr
  have hg := (differentiableOn_dslope (closedBall_mem_nhds_of_mem hρ)).mpr hf
  refine ⟨hg, fun z hz' => ?_⟩
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hg.diffContOnCl_ball Subset.rfl)
  · rw [frontier_ball c (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    intro w hw
    have h := hb w (sphere_subset_closedBall hw)
    have he (v : ℂ) : ‖f v‖ = dist v ρ * ‖dslope f ρ v‖ := by
      rw [dist_eq, ← norm_mul, ← smul_eq_mul, sub_smul_dslope_of_zero hz]
    rw [he w, he c] at h
    have hd := dist_triangle w ρ c
    rw [mem_sphere] at hw
    rw [mem_ball, dist_comm] at hr
    rw [dist_comm ρ c] at hd
    have he' : dist c ρ ≤ dist w ρ / 2 := by linarith
    apply le_of_mul_le_mul_left _ (show 0 < dist w ρ by linarith)
    exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he'
      (norm_nonneg _)) hA).trans_eq (by ring))
  · rwa [closure_ball c (by norm_num : (1 / 2 : ℝ) ≠ 0)]

-- As in `MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion`, removing a zero
-- halves the relative disk bound. Here the induction estimates a finite change in
-- log modulus, rather than the logarithmic derivative at a second point.
private lemma comparison {c : ℂ} {h M : ℝ} (hh : 0 < h) (hu : h ≤ 1 / 16) (hM : 0 < M)
    (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (ha : A < 2 ^ n) (hm : A ≤ Real.exp M)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall c (1 / 2)))
    (hc : f c ≠ 0) (hs : f (c - h) ≠ 0)
    (hb : ∀ z ∈ closedBall c (1 / 2), ‖f z‖ ≤ A * ‖f c‖)
    (hz : ∀ z ∈ ball c (1 / 8), f z = 0 → 2 * h ≤ (c - z).re) :
    Real.log ‖f c‖ - Real.log ‖f (c - h)‖ ≤ 4 * h * (logDeriv f c).re + 160 * h * M := by
  induction n generalizing A f with
  | zero =>
    rw [pow_zero] at ha
    exact ((mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr hc)).not_ge
      (by simpa using hb c (mem_closedBall_self (by norm_num)))).elim
  | succ n ih =>
    by_cases he : ∀ z ∈ ball c (1 / 8), f z ≠ 0
    · have hsub : ball c (1 / 8) ⊆ closedBall c (1 / 2) :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
      exact zero_free hh hu hM (hf.mono hsub) he fun z h =>
        (hb z (hsub h)).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    push Not at he
    obtain ⟨ρ, hr, hρ⟩ := he
    obtain ⟨hg, hbg⟩ := remove_zero hA hf hb hr hρ
    let g := dslope f ρ
    have he (z : ℂ) : f z = (z - ρ) * g z := (sub_smul_dslope_of_zero hρ z).symm
    rw [he c] at hc
    rw [he (c - h)] at hs
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hc
    obtain ⟨h3, h4⟩ := mul_ne_zero_iff.mp hs
    rw [pow_succ] at ha
    have hi := ih (A := A / 2) (by positivity) (by linarith) (by linarith) hg h2 h4 hbg
      (fun z h e => hz z h (by rw [he, show g z = 0 from e, mul_zero]))
    have hd : DifferentiableAt ℂ g c := hg.differentiableAt (closedBall_mem_nhds _ (by norm_num))
    have hl : logDeriv f c = (c - ρ)⁻¹ + logDeriv g c := by
      have he' : f = (fun z => z - ρ) * g := funext he
      rw [he', logDeriv_mul c h1 h2 (by fun_prop) hd]
      simp [logDeriv_apply]
    rw [hl, add_re, he c, he (c - h), norm_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2),
      Real.log_mul (norm_ne_zero_iff.mpr h3) (norm_ne_zero_iff.mpr h4),
      sub_right_comm c (h : ℂ) ρ]
    change Real.log ‖g c‖ - Real.log ‖g (c - h)‖ ≤ 4 * h * (logDeriv g c).re + 160 * h * M at hi
    linarith only [hi, zero_effect hh (hz ρ hr hρ)]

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

private lemma bound_deriv {s : ℂ} (hs : 1 < s.re) :
    (logDeriv riemannZeta s).re ≤ ‖logDeriv riemannZeta (s.re : ℂ)‖ := by
  have h := series_bound (g := ArithmeticFunction.vonMangoldt)
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s.re) hs)
    (fun n => (Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le)
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s.re) hs,
    neg_div, neg_div, norm_neg, norm_neg] at h
  exact (re_le_norm _).trans h

private lemma near_one : ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
    ‖riemannZeta (1 + (h : ℂ))‖ ≤ 2 / h ∧ ‖logDeriv riemannZeta (1 + (h : ℂ))‖ ≤ 2 / h := by
  obtain ⟨C, a, ha, hc⟩ := exists_norm_logDeriv_riemannZeta_le_inv_norm_add
  have ht : Tendsto (fun h : ℝ => 1 + (h : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (show Continuous (fun h : ℝ => 1 + (h : ℂ)) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have h0 : h ≠ 0 := (show 0 < h from hh).ne'
      simp [h0]
  have hZ := ((riemannZeta_residue_one.comp ht).norm).eventually_lt_const
    (show ‖(1 : ℂ)‖ < 2 by simp)
  have hC : ∀ᶠ h : ℝ in 𝓝[>] 0, C * h < 1 := by
    have hh : Tendsto (fun h : ℝ => C * h) (𝓝[>] 0) (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul nhdsWithin_le_nhds
    exact hh.eventually_lt_const (by simp)
  obtain ⟨d, hd, hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hZ.and hC)
  refine ⟨min d a, lt_min hd ha, fun h hh hu => ?_⟩
  obtain ⟨hz, hc'⟩ := hd' (show h ∈ Ioo 0 d from ⟨hh, (lt_min_iff.mp hu).1⟩)
  simp only [Function.comp_apply, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hh.le] at hz
  have hh' := hc h 0 hh (lt_min_iff.mp hu).2 (by norm_num)
  rw [ofReal_zero, zero_mul, add_zero, add_zero, Complex.norm_of_nonneg hh.le] at hh'
  refine ⟨(le_div_iff₀ hh).mpr (by rw [mul_comm]; exact hz.le), hh'.trans ?_⟩
  rw [le_div_iff₀ hh, add_mul, div_mul_cancel₀ _ hh.ne']
  linarith

private lemma disk_bounds {y h : ℝ} (hy : 4 ≤ y) (hh : 0 < h) (hu : h ≤ 1 / 16)
    {z : ℂ} (hz : z ∈ closedBall (1 + h + y * I) (1 / 2)) :
    1 / 2 ≤ z.re ∧ z.re ≤ 2 ∧ 1 ≤ z.im ∧ z.im ≤ 2 * y := by
  rw [mem_closedBall, dist_eq] at hz
  have hr := abs_le.mp ((abs_re_le_norm _).trans hz)
  have hi := abs_le.mp ((abs_im_le_norm _).trans hz)
  simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im, mul_I_re,
    mul_I_im] at hr hi
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private lemma growth_disk (d : ℝ) (hd : 0 < d) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ y : ℝ in atTop,
    ∀ h : ℝ, h = d / Real.log y → h ≤ 1 / 16 →
    ‖riemannZeta (1 + h + y * I)‖⁻¹ ≤ 2 / h → ∀ z ∈ closedBall (1 + h + y * I) (1 / 2),
    ‖riemannZeta z‖ ≤ Real.exp (K * Real.log y) * ‖riemannZeta (1 + h + y * I)‖ := by
  obtain ⟨C, A, hC, hA, hg⟩ := exists_norm_riemannZeta_le_rpow (σ₀ := 1 / 2) (by norm_num) 2
  refine ⟨A + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (C * 2 ^ A * 2 / d)]
    with y hy hcy h he hu hi z hz
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log y := Real.log_pos (by linarith)
  have hh : 0 < h := he.symm ▸ div_pos hd hl
  obtain ⟨h0, h1, h2, h3⟩ := disk_bounds hy hh hu hz
  have hb := hg z h0 h1 (h2.trans (le_abs_self _))
  rw [abs_of_pos (by linarith : 0 < z.im)] at hb
  have hc : 0 < ‖riemannZeta (1 + h + y * I)‖ := norm_pos_iff.mpr
    (riemannZeta_ne_zero_of_one_le_re (by simpa using hh.le))
  rw [← mul_inv_le_iff₀ hc]
  calc
    _ ≤ C * (2 * y) ^ A * (2 / h) := by
      apply mul_le_mul _ hi (by positivity) (by positivity)
      exact hb.trans (by gcongr)
    _ = C * 2 ^ A * 2 / d * Real.log y * y ^ A := by
      rw [Real.mul_rpow (by norm_num) hy0.le, he]; field_simp
    _ ≤ y * y * y ^ A := by gcongr; exact Real.log_le_self hy0.le
    _ = _ := by
      rw [mul_comm (A + 2), ← Real.rpow_def_of_pos hy0, Real.rpow_add hy0, Real.rpow_two]
      ring

private lemma zero_gap {y h c : ℝ} (hy : 4 ≤ y) (hh : 0 < h) (hu : h ≤ 1 / 16)
    (hgap : h = (c / 2) / Real.log y)
    (hz : ∀ z : ℂ, z ≠ 1 → 1 - c / Real.log (2 + |z.im|) < z.re → riemannZeta z ≠ 0)
    (z : ℂ) (hmem : z ∈ ball (1 + h + y * I) (1 / 8)) (he : riemannZeta z = 0) :
    2 * h ≤ (1 + h + y * I - z).re := by
  obtain ⟨_, _, h1, h2⟩ := disk_bounds hy hh hu (z := z)
    (ball_subset_closedBall (ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2) hmem))
  have hn : z ≠ 1 := by intro e; norm_num [e] at h1
  have hnz := le_of_not_gt fun hh => hz z hn hh he
  rw [abs_of_pos (by linarith : 0 < z.im)] at hnz
  have hx : Real.log (2 + z.im) ≤ 2 * Real.log y := by
    have h := Real.log_le_log (by linarith : 0 < 2 + z.im)
      (show 2 + z.im ≤ y ^ 2 by nlinarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hl := Real.log_pos (show 1 < y by linarith)
  have hle : h ≤ c / Real.log (2 + z.im) := by
    rw [le_div_iff₀ (Real.log_pos (by linarith))]
    exact (mul_le_mul_of_nonneg_left hx hh.le).trans_eq (by rw [hgap]; field_simp)
  rw [sub_re, add_re, add_re, one_re, ofReal_re, mul_I_re, ofReal_im]
  linarith

open MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted

/-- The reciprocal of the modulus of zeta on `1 + iy` grows at most logarithmically
as `y` tends to positive infinity. -/
private theorem reciprocal : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop,
    ‖riemannZeta (1 + y * I)‖⁻¹ ≤ C * Real.log y := by
  obtain ⟨a, ha, hz⟩ := riemannZeta_ne_zero_of_classical_zero_free_region
  obtain ⟨d, hd, hnear⟩ := near_one
  obtain ⟨K, hk, hG⟩ := growth_disk (a / 2) (by positivity)
  let D := 8 + 160 * (a / 2) * K
  refine ⟨Real.exp D * 2 / (a / 2), by positivity, ?_⟩
  have ht := Real.tendsto_log_atTop.const_div_atTop (a / 2)
  filter_upwards [eventually_ge_atTop (4 : ℝ), ht.eventually_lt_const hd,
    ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16), hG] with y hy hd' hu hg
  let h := (a / 2) / Real.log y
  have hl := Real.log_pos (show 1 < y by linarith)
  have hh : 0 < h := by unfold h; positivity
  let c : ℂ := 1 + h + y * I
  have he : c.re = 1 + h := by simp [c]
  have hc : 1 < c.re := by rw [he]; linarith
  have hc0 := riemannZeta_ne_zero_of_one_le_re hc.le
  have hs : c - h = 1 + y * I := by unfold c; ring
  have hs0 : riemannZeta (c - h) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs]; simp)
  have hb := bound_inv hc
  have hD := bound_deriv hc
  rw [he, ofReal_add, ofReal_one] at hb hD
  obtain ⟨h1, h2⟩ := hnear h hh hd'
  have hinv := hb.trans h1
  have hder := hD.trans h2
  have hf : DifferentiableOn ℂ riemannZeta (closedBall c (1 / 2)) := by
    intro z hmem
    have hi := (disk_bounds hy hh hu.le hmem).2.2.1
    exact (differentiableAt_riemannZeta (by intro e; norm_num [e] at hi)).differentiableWithinAt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.exp (K * Real.log y)) (by norm_num : (1 : ℝ) < 2)
  have hcomp := comparison hh hu.le (mul_pos hk hl) n (Real.exp_pos _).le hn le_rfl hf hc0 hs0
    (hg h rfl hu.le hinv) (zero_gap hy hh hu.le rfl hz)
  have hlog : Real.log ‖riemannZeta c‖ - Real.log ‖riemannZeta (c - h)‖ ≤ D := by
    refine hcomp.trans ?_
    have hmul : h * Real.log y = a / 2 := div_mul_cancel₀ _ hl.ne'
    have hle := (le_div_iff₀ hh).mp hder
    unfold D
    linarith only [hle, congrArg (fun x => x * K) hmul]
  rw [← Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hs0),
    Real.log_le_iff_le_exp (div_pos (norm_pos_iff.mpr hc0) (norm_pos_iff.mpr hs0))] at hlog
  rw [← hs]
  calc
    _ = (‖riemannZeta c‖ / ‖riemannZeta (c - h)‖) * ‖riemannZeta c‖⁻¹ := by
      have hp := norm_pos_iff.mpr hc0
      rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hp.ne', one_mul]
    _ ≤ Real.exp D * (2 / h) := mul_le_mul hlog hinv (by positivity) (by positivity)
    _ = _ := by unfold h; field_simp

end ZetaMoment

/-! ## The weighted fourth moment -/

open Complex Filter MeasureTheory Set

private lemma zetaLineContinuous :
    ContinuousOn (fun t : ℝ => ‖riemannZeta (1 + 2 * t * I)‖⁻¹) (Ici 10) := by
  intro t ht
  have ht' : 10 ≤ t := ht
  have hn : 1 + 2 * t * I ≠ (1 : ℂ) := by
    intro h
    have he := congrArg Complex.im h
    norm_num at he
    linarith
  have hz := riemannZeta_ne_zero_of_one_le_re (s := 1 + 2 * t * I) (by simp)
  have hc := (differentiableAt_riemannZeta hn).continuousAt.comp
    (f := fun t : ℝ => 1 + 2 * t * I) (by fun_prop)
  exact (hc.norm.inv₀ (norm_ne_zero_iff.mpr hz)).continuousWithinAt

private lemma zetaLineBound : ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 ≤ Real.log T →
    ∀ t ∈ Icc (10 : ℝ) T, ‖riemannZeta (1 + 2 * t * I)‖⁻¹ ≤ D * Real.log T := by
  obtain ⟨C, hc, h⟩ := ZetaMoment.reciprocal
  obtain ⟨Y, hy⟩ := eventually_atTop.mp h
  obtain ⟨B, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (zetaLineContinuous.mono (show Icc 10 Y ⊆ Ici (10 : ℝ) from Icc_subset_Ici_self))
  refine ⟨max B (2 * C), le_max_of_le_right (by positivity), fun T hT t ht => ?_⟩
  by_cases hty : Y ≤ 2 * t
  · have h0 : 0 < t := by linarith [ht.1]
    have hl : Real.log (2 * t) ≤ 2 * Real.log T := by
      rw [Real.log_mul (by norm_num) h0.ne']
      linarith [Real.log_le_log h0 ht.2, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h' := hy (2 * t) hty
    push_cast at h'
    refine h'.trans ((mul_le_mul_of_nonneg_left hl hc.le).trans ?_)
    rw [← mul_assoc, mul_comm C]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · have hm := hb t ⟨ht.1, by linarith [ht.1]⟩
    exact ((le_abs_self _).trans hm).trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (le_max_of_le_right (by positivity)) hT))

/-- **A weighted fourth-moment bound for $\zeta$ on the critical line.** There are real constants
$C$ and $T_0$ such that for every real $T \ge T_0$,
$$\int_{10}^{T} \frac{|\zeta(1/2 + it)|^4}{|\zeta(1 + 2it)|} \, dt \le C T (\log T)^5.$$

Source: M. S. Datt, Ekta Soni, and A. Sankaranarayanan, *On the Asymptotic Formula for the
Gcd-Sum Function*, INTEGERS 26 (2026), Article A70, Lemma 5 (`integers-2026-A70-lem-5`). -/
public theorem riemannZeta_fourth_moment_div_le :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∫ t in (10 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 4 / ‖riemannZeta (1 + 2 * t * I)‖ ≤
        C * T * Real.log T ^ 5 := by
  obtain ⟨C, hc, h⟩ := ZetaMoment.fourth_moment
  obtain ⟨D, hd, hD⟩ := zetaLineBound
  refine ⟨C * 2 * 2 ^ 4 * D, max 10 (Real.exp 20), fun T ht => ?_⟩
  obtain ⟨hT, hT'⟩ := max_le_iff.mp ht
  have ht0 : 0 < T := by linarith
  have hl : 20 ≤ Real.log T := (Real.le_log_iff_exp_le ht0).mpr hT'
  have hl0 : 0 < Real.log T := by linarith
  let N := ⌈T⌉₊
  have hn : T ≤ N := Nat.le_ceil T
  have hm : (N : ℝ) ≤ 2 * T := by linarith [show (N : ℝ) < T + 1 from Nat.ceil_lt_add_one ht0.le]
  have hlN := Real.log_le_log ht0 hn
  have hu : 1 + Real.log N ≤ 2 * Real.log T := by
    have h2 := Real.log_le_log (ht0.trans_le hn) hm
    rw [Real.log_mul (by norm_num) ht0.ne'] at h2
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  let f (t : ℝ) := ‖riemannZeta (1 / 2 + t * I)‖ ^ 4
  have hf : Continuous f := ZetaMoment.critical_continuous
  have hb : (∫ t in (10 : ℝ)..T, f t) ≤ C * N * (1 + Real.log N) ^ 4 := by
    refine (intervalIntegral.integral_mono_interval le_rfl hT hn
      (Filter.Eventually.of_forall fun t => by unfold f; positivity)
      (hf.intervalIntegrable _ _)).trans
        (h N (hT.trans hn) (by linarith))
  simp_rw [div_eq_mul_inv (‖riemannZeta (1 / 2 + _ * I)‖ ^ 4)]
  have hfg := (hf.continuousOn.mul (zetaLineContinuous.mono
    (show Icc 10 T ⊆ Ici (10 : ℝ) from Icc_subset_Ici_self))).intervalIntegrable_of_Icc
      (μ := volume) hT
  refine le_trans (intervalIntegral.integral_mono_on hT hfg
    ((hf.intervalIntegrable 10 T).mul_const (D * Real.log T)) (fun t hmem =>
      mul_le_mul_of_nonneg_left (hD T (by linarith) t hmem) (by positivity))) ?_
  rw [intervalIntegral.integral_mul_const]
  calc
    _ ≤ C * N * (1 + Real.log N) ^ 4 * (D * Real.log T) := by gcongr
    _ ≤ C * (2 * T) * (2 * Real.log T) ^ 4 * (D * Real.log T) := by
      have := Real.log_natCast_nonneg N
      gcongr
    _ = _ := by ring

end MetaMathlibExt
