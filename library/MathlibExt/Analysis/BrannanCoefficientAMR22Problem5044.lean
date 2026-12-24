/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Brannan's odd coefficient bound for β = 1

We prove the bound for the odd partial sums of the binomial series on the unit circle.
Near `-1` we estimate the difference of the partial sums directly. Away from `-1`
we use the differential identity for a partial sum to estimate its normalized remainder.

W. K. Hayman and E. F. Lingham, Research Problems in Function Theory,
Fiftieth Anniversary Edition (2019), arXiv:1809.07200, Problem 5.44 (D. A. Brannan).


## Attribution
Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 5.44 (D. A. Brannan). UnsolvedMath record UM-02305044
(`AMR-022-5044`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.BrannanCoefficientAMR22Problem5044Wanted

/-- The coefficient `A_n(x)` of `zⁿ` in `(1 + x z)^α / (1 - z) = ∑ A_n(x) zⁿ`:
`A_n(x) = ∑_{j=0}^{n} binom(α, j) x^j`, with `binom(α, j) = α (α - 1) ⋯ (α - j + 1) / j!`. -/
noncomputable def brannanCoeff (α : ℝ) (x : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (((descPochhammer ℝ j).eval α / j.factorial : ℝ) : ℂ) * x ^ j

/-- Brannan's conjecture for `β = 1`: for `0 < α < 1`, `|x| = 1` and every `n ≥ 1`,
`|A_{2n+1}(x)| ≤ |A_{2n+1}(1)|`. Hayman–Lingham Problem 5.44 asks this for `n ≥ 2`, the case
`n = 1` being already known; the statement covers every odd index `2n + 1 ≥ 3`, that known case
included. -/
def brannanOddCoefficientBound : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ x : ℂ, ‖x‖ = 1 → ∀ n : ℕ, 1 ≤ n →
    ‖brannanCoeff α x (2 * n + 1)‖ ≤ ‖brannanCoeff α 1 (2 * n + 1)‖

open Set

private noncomputable def binomCoeff (α : ℝ) (j : ℕ) : ℝ :=
  (descPochhammer ℝ j).eval α / j.factorial

@[simp] private lemma binomCoeff_zero (α : ℝ) : binomCoeff α 0 = 1 := by
  simp [binomCoeff]

private lemma binomCoeff_rec (α : ℝ) (j : ℕ) :
    (j + 1 : ℝ) * binomCoeff α (j + 1) = (α - j) * binomCoeff α j := by
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hj' : (j + 1 : ℝ) ≠ 0 := by positivity
  unfold binomCoeff
  rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

@[simp] private lemma binomCoeff_one (α : ℝ) : binomCoeff α 1 = α := by
  simpa using binomCoeff_rec α 0

private lemma binomCoeff_weight (α : ℝ) (hα : 0 < α) (hα' : α < 1) (j : ℕ) :
    0 ≤ (-1 : ℝ) ^ j * ((j + 1 : ℝ) * binomCoeff α (j + 1)) ∧
      |(j + 1 : ℝ) * binomCoeff α (j + 1)| ≤ α := by
  induction j with
  | zero => simpa [abs_of_pos hα] using hα.le
  | succ j ih =>
    have hj : 0 < (j + 1 : ℝ) := by positivity
    have hdiff : 0 ≤ (j + 1 : ℝ) - α := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hrec := binomCoeff_rec α (j + 1)
    push_cast at hrec
    simp only [Nat.cast_succ]
    rw [hrec, pow_succ]
    constructor
    · have heq :
          (-1 : ℝ) ^ j * -1 * ((α - (j + 1 : ℝ)) * binomCoeff α (j + 1)) =
            ((j + 1 : ℝ) - α) / (j + 1) *
              ((-1 : ℝ) ^ j * ((j + 1 : ℝ) * binomCoeff α (j + 1))) := by
        field_simp; ring
      rw [heq]
      exact mul_nonneg (div_nonneg hdiff hj.le) ih.1
    · rw [abs_mul, abs_of_nonpos (by linarith : α - (j + 1 : ℝ) ≤ 0)]
      have h := ih.2
      rw [abs_mul, abs_of_pos hj] at h
      nlinarith [mul_nonneg hα.le (abs_nonneg (binomCoeff α (j + 1)))]

private lemma brannanCoeff_succ (α : ℝ) (z : ℂ) (m : ℕ) :
    brannanCoeff α z (m + 1) =
      brannanCoeff α z m + (binomCoeff α (m + 1) : ℂ) * z ^ (m + 1) := by
  rw [brannanCoeff, Finset.sum_range_succ]
  rfl

@[simp] private lemma brannanCoeff_zero_index (α : ℝ) (z : ℂ) :
    brannanCoeff α z 0 = 1 := by
  simp [brannanCoeff]

@[simp] private lemma brannanCoeff_zero_point (α : ℝ) (m : ℕ) :
    brannanCoeff α 0 m = 1 := by
  induction m with
  | zero => simp
  | succ m ih => simp [brannanCoeff_succ, ih]

private noncomputable def coeffDeriv (α : ℝ) (z : ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range m, (j + 1 : ℂ) * (binomCoeff α (j + 1) : ℂ) * z ^ j

private lemma hasDerivAt_brannanCoeff (α : ℝ) (z : ℂ) (m : ℕ) :
    HasDerivAt (fun w => brannanCoeff α w m) (coeffDeriv α z m) z := by
  induction m with
  | zero => simpa [coeffDeriv] using hasDerivAt_const z (1 : ℂ)
  | succ m ih =>
    have hp : HasDerivAt (fun w : ℂ => w ^ (m + 1)) ((m + 1 : ℂ) * z ^ m) z := by
      simpa using hasDerivAt_pow (m + 1) z
    have hsum : coeffDeriv α z (m + 1) = coeffDeriv α z m +
        (m + 1 : ℂ) * (binomCoeff α (m + 1) : ℂ) * z ^ m := by
      simp only [coeffDeriv, Finset.sum_range_succ]
    rw [hsum]
    simp only [brannanCoeff_succ]
    convert ih.add (hp.const_mul (binomCoeff α (m + 1) : ℂ)) using 1
    ring

private noncomputable def lastCoeff (α : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) - α) * binomCoeff α m

private lemma coeffDeriv_identity (α : ℝ) (z : ℂ) (m : ℕ) :
    (1 + z) * coeffDeriv α z m =
      (α : ℂ) * brannanCoeff α z m + (lastCoeff α m : ℂ) * z ^ m := by
  induction m with
  | zero => simp [coeffDeriv, lastCoeff]
  | succ m ih =>
    have hrec :
        (m + 1 : ℂ) * (binomCoeff α (m + 1) : ℂ) = -(lastCoeff α m : ℂ) := by
      have hr : (m + 1 : ℝ) * binomCoeff α (m + 1) = -lastCoeff α m := by
        rw [binomCoeff_rec, lastCoeff]
        ring
      exact_mod_cast hr
    unfold coeffDeriv at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih, brannanCoeff_succ, pow_succ]
    simp only [lastCoeff, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
      Nat.cast_succ] at hrec ⊢
    push_cast
    linear_combination z ^ m * hrec

private lemma lastCoeff_bounds (α : ℝ) (hα : 0 < α) (hα' : α < 1) (n : ℕ) :
    0 ≤ lastCoeff α (2 * n + 1) ∧ lastCoeff α (2 * n + 1) ≤ α := by
  have h := binomCoeff_weight α hα hα' (2 * n)
  simp only [pow_mul, neg_one_sq, one_pow, one_mul] at h
  have hn : 0 < ((2 * n : ℕ) : ℝ) + 1 := by positivity
  have hb := nonneg_of_mul_nonneg_right h.1 hn
  have hm : 0 ≤ ((2 * n : ℕ) : ℝ) + 1 - α := by linarith
  rw [abs_of_nonneg h.1] at h
  unfold lastCoeff
  push_cast at h hn hm ⊢
  exact ⟨mul_nonneg hm hb, (mul_le_mul_of_nonneg_right (by linarith) hb).trans h.2⟩

private lemma norm_pow_sub_pow_le (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (j : ℕ) :
    ‖x ^ j - y ^ j‖ ≤ j * ‖x - y‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      ‖x ^ (j + 1) - y ^ (j + 1)‖ = ‖x ^ j * (x - y) + (x ^ j - y ^ j) * y‖ := by
        congr 1
        rw [pow_succ, pow_succ]
        ring
      _ ≤ ‖x ^ j * (x - y)‖ + ‖(x ^ j - y ^ j) * y‖ := norm_add_le _ _
      _ ≤ (j + 1 : ℕ) * ‖x - y‖ := by
        simp only [norm_mul, norm_pow, hx, hy, one_pow, one_mul, mul_one, Nat.cast_succ]
        linarith

private lemma coeff_sub_le (α : ℝ) (hα : 0 < α) (hα' : α < 1) (x : ℂ) (hx : ‖x‖ = 1)
    (m : ℕ) : ‖brannanCoeff α x m - brannanCoeff α (-1) m‖ ≤ m * α * ‖x + 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [brannanCoeff_succ]
    rw [add_sub_add_comm, ← mul_sub]
    refine (norm_add_le _ _).trans ?_
    have hp := norm_pow_sub_pow_le x (-1) hx (by simp) (m + 1)
    rw [sub_neg_eq_add] at hp
    have hh := (binomCoeff_weight α hα hα' m).2
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m + 1 : ℝ))] at hh
    rw [norm_mul, Complex.norm_real]
    calc
      _ ≤ m * α * ‖x + 1‖ + |binomCoeff α (m + 1)| * ((m + 1 : ℕ) * ‖x + 1‖) :=
        add_le_add ih (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
      _ ≤ (m + 1 : ℕ) * α * ‖x + 1‖ := by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (x + 1))]

private lemma coeff_gap (α : ℝ) (hα : 0 < α) (hα' : α < 1) (m : ℕ) (hm : 1 ≤ m) :
    (brannanCoeff α (-1) m).re + 2 * α ≤ (brannanCoeff α 1 m).re := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [brannanCoeff_succ, Complex.add_re]; linarith
    | succ m =>
      have h := ih (Nat.succ_pos m)
      have hw := (binomCoeff_weight α hα hα' (m + 1)).1
      rw [brannanCoeff_succ α (-1) (m + 1), brannanCoeff_succ α 1 (m + 1)]
      rcases Nat.even_or_odd (m + 1) with he | ho
      · have hp : (-1 : ℂ) ^ (m + 1 + 1) = -1 := (he.add_odd odd_one).neg_one_pow
        have hb : 0 ≤ binomCoeff α (m + 1 + 1) := by
          rw [he.neg_one_pow, one_mul] at hw
          exact nonneg_of_mul_nonneg_right hw (by positivity)
        simp only [hp, one_pow, mul_one, mul_neg, Complex.add_re, Complex.neg_re,
          Complex.ofReal_re]
        linarith
      · have hp : (-1 : ℂ) ^ (m + 1 + 1) = 1 := (ho.add_odd odd_one).neg_one_pow
        simp only [hp, one_pow, mul_one, Complex.add_re, Complex.ofReal_re]
        linarith

private lemma bound_near_neg_one (α : ℝ) (hα : 0 < α) (hα' : α < 1) (x : ℂ)
    (hx : ‖x‖ = 1) (n : ℕ) (hnear : (2 * n + 1 : ℕ) * ‖x + 1‖ ≤ 2) :
    ‖brannanCoeff α x (2 * n + 1)‖ ≤ ‖brannanCoeff α 1 (2 * n + 1)‖ := by
  let m := 2 * n + 1
  have hm : Odd m := ⟨n, rfl⟩
  have hlast := (lastCoeff_bounds α hα hα' n).1
  have he := coeffDeriv_identity α (-1) m
  simp only [add_neg_cancel, zero_mul, hm.neg_one_pow, mul_neg, mul_one] at he
  have him := congrArg Complex.im he
  have hre := congrArg Complex.re he
  simp only [Complex.zero_im, Complex.zero_re, Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, Complex.neg_re,
    zero_mul, add_zero, neg_zero, sub_zero] at him hre
  have hreal : 0 ≤ (brannanCoeff α (-1) m).re :=
    nonneg_of_mul_nonneg_left (by linarith) hα
  have himzero : (brannanCoeff α (-1) m).im = 0 :=
    (mul_eq_zero.mp him.symm).resolve_left hα.ne'
  have hnorm : ‖brannanCoeff α (-1) m‖ = (brannanCoeff α (-1) m).re := by
    conv_lhs =>
      rw [← Complex.re_add_im (brannanCoeff α (-1) m), himzero]
    simp [abs_of_nonneg hreal]
  have hsub := coeff_sub_le α hα hα' x hx m
  calc
    ‖brannanCoeff α x m‖ ≤
        ‖brannanCoeff α x m - brannanCoeff α (-1) m‖ + ‖brannanCoeff α (-1) m‖ := by
      simpa using norm_add_le (brannanCoeff α x m - brannanCoeff α (-1) m)
        (brannanCoeff α (-1) m)
    _ ≤ (brannanCoeff α (-1) m).re + 2 * α := by
      rw [hnorm]
      change (m : ℝ) * ‖x + 1‖ ≤ 2 at hnear
      nlinarith [mul_le_mul_of_nonneg_left hnear hα.le]
    _ ≤ (brannanCoeff α 1 m).re := coeff_gap α hα hα' m (by dsimp [m]; omega)
    _ ≤ ‖brannanCoeff α 1 m‖ := Complex.re_le_norm _

private lemma ray_re_pos (x : ℂ) (hx : ‖x‖ = 1) (h : 0 < ‖1 + x‖)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 + (t : ℂ) * x).re := by
  have hx_sq := Complex.sq_norm x
  rw [hx, Complex.normSq_apply] at hx_sq
  have hsum := Complex.sq_norm (1 + x)
  rw [Complex.normSq_apply] at hsum
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hsum
  have hx_re : -1 < x.re := by nlinarith
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  by_cases hnonneg : 0 ≤ x.re
  · linarith [mul_nonneg ht.1 hnonneg]
  · linarith [mul_le_mul_of_nonpos_right ht.2 (le_of_not_ge hnonneg)]

private lemma ray_norm_bound (x : ℂ) (hx : ‖x‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    (‖1 + x‖ / 2) * (1 + t) ≤ ‖1 + (t : ℂ) * x‖ := by
  have hx_sq := Complex.sq_norm x
  rw [hx, Complex.normSq_apply] at hx_sq
  have hsum := Complex.sq_norm (1 + x)
  have hray := Complex.sq_norm (1 + (t : ℂ) * x)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im, zero_add, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hsum hray
  have hd : ‖1 + (t : ℂ) * x‖ ^ 2 - ((‖1 + x‖ / 2) * (1 + t)) ^ 2 =
      (1 - t) ^ 2 * (1 - x.re) / 2 := by
    rw [hray]
    linear_combination ((1 + t) ^ 2 / 4 - t ^ 2) * hx_sq - ((1 + t) ^ 2 / 4) * hsum
  have hxre : x.re ≤ 1 := by simpa [hx] using Complex.re_le_norm x
  have hp := mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.mpr hxre)
  have ha : 0 ≤ (‖1 + x‖ / 2) * (1 + t) := by positivity
  nlinarith [norm_nonneg (1 + (t : ℂ) * x)]

private noncomputable def rayKernel (α : ℝ) (m : ℕ) (x : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ m * (1 + (t : ℂ) * x) ^ (-(α : ℂ) - 1)

private noncomputable def realKernel (α : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  t ^ m * (1 + t) ^ (-α - 1)

private lemma continuousOn_rayKernel (α : ℝ) (m : ℕ) (x : ℂ)
    (hx : ‖x‖ = 1) (hu : 0 < ‖1 + x‖) :
    ContinuousOn (rayKernel α m x) (Icc (0 : ℝ) 1) := by
  apply (Complex.continuous_ofReal.pow m).continuousOn.mul
  refine (continuous_const.add
    (Complex.continuous_ofReal.mul continuous_const)).continuousOn.cpow_const ?_
  intro t ht
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (ray_re_pos x hx hu t ht))

private lemma continuousOn_realKernel (α : ℝ) (m : ℕ) :
    ContinuousOn (realKernel α m) (Icc (0 : ℝ) 1) := by
  apply (continuous_id.pow m).continuousOn.mul
  apply (continuous_const.add continuous_id).continuousOn.rpow_const
  intro t ht
  exact Or.inl (by change 1 + t ≠ 0; linarith [ht.1])

private lemma hasDerivAt_scaledCoeff (α : ℝ) (m : ℕ) (x : ℂ) (t : ℝ)
    (ht : 0 < (1 + (t : ℂ) * x).re) :
    HasDerivAt (fun s : ℝ => (1 + (s : ℂ) * x) ^ (-(α : ℂ)) *
        brannanCoeff α ((s : ℂ) * x) m)
      ((lastCoeff α m : ℂ) * x ^ (m + 1) * rayKernel α m x t) t := by
  let z : ℂ := (t : ℂ) * x
  have hs : 1 + z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl ht)
  have hz : 1 + z ≠ 0 := Complex.slitPlane_ne_zero hs
  have hlinear : HasDerivAt (fun w : ℂ => w * x) x (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const x
  have hbase : HasDerivAt (fun w : ℂ => 1 + w * x) x (t : ℂ) :=
    hlinear.const_add 1
  have h₁ := (hbase.cpow_const (c := -(α : ℂ)) hs).comp_ofReal
  have h₂ := ((hasDerivAt_brannanCoeff α z m).comp (t : ℂ) hlinear).comp_ofReal
  have hproduct := h₁.fun_mul h₂
  simp only [Function.comp_apply] at hproduct
  convert hproduct using 1
  change (lastCoeff α m : ℂ) * x ^ (m + 1) * rayKernel α m x t =
    (-(α : ℂ) * (1 + z) ^ (-(α : ℂ) - 1) * x) * brannanCoeff α z m +
      (1 + z) ^ (-(α : ℂ)) * (coeffDeriv α z m * x)
  have hpow : (1 + z) ^ (-(α : ℂ)) = (1 + z) ^ (-(α : ℂ) - 1) * (1 + z) := by
    conv_lhs => rw [← sub_add_cancel (-(α : ℂ)) (1 : ℂ)]
    rw [Complex.cpow_add _ _ hz, Complex.cpow_one]
  rw [hpow]
  calc
    _ = (1 + z) ^ (-(α : ℂ) - 1) * x * ((lastCoeff α m : ℂ) * z ^ m) := by
      rw [rayKernel, pow_succ, mul_pow]
      ring
    _ = _ := by
      linear_combination -((1 + z) ^ (-(α : ℂ) - 1) * x) * coeffDeriv_identity α z m

private lemma coeff_integral (α : ℝ) (m : ℕ) (x : ℂ) (hx : ‖x‖ = 1)
    (hu : 0 < ‖1 + x‖) :
    brannanCoeff α x m = (1 + x) ^ (α : ℂ) *
      (1 + (lastCoeff α m : ℂ) * x ^ (m + 1) * ∫ t in (0 : ℝ)..1, rayKernel α m x t) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hc := continuousOn_rayKernel α m x hx hu
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (1 + (t : ℂ) * x) ^ (-(α : ℂ)) * brannanCoeff α ((t : ℂ) * x) m)
    (f' := fun t : ℝ => (lastCoeff α m : ℂ) * x ^ (m + 1) * rayKernel α m x t)
    (a := 0) (b := 1)
    (fun t ht =>
      hasDerivAt_scaledCoeff α m x t (ray_re_pos x hx hu t (by simpa [uIcc_of_le h01] using ht)))
    ((continuousOn_const.mul hc).intervalIntegrable_of_Icc h01)
  rw [intervalIntegral.integral_const_mul] at hd
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, add_zero,
    Complex.one_cpow, brannanCoeff_zero_point] at hd
  have hz : 1 + x ≠ 0 := norm_pos_iff.mp hu
  rw [← sub_eq_iff_eq_add'.mp hd.symm, ← mul_assoc, ← Complex.cpow_add _ _ hz,
    add_neg_cancel, Complex.cpow_zero, one_mul]

private lemma rayKernel_one (α : ℝ) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    rayKernel α m 1 t = (realKernel α m t : ℂ) := by
  simp only [rayKernel, realKernel, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [Complex.ofReal_cpow (by positivity : 0 ≤ 1 + t)]
  push_cast
  rfl

private lemma realKernel_bounds (α : ℝ) (hα : 0 < α) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ realKernel α m t ∧ realKernel α m t ≤ t ^ m := by
  unfold realKernel
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ 1 + t)
    (by linarith : -α - 1 ≤ 0)
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity) hpow⟩

private lemma integral_realKernel_bounds (α : ℝ) (hα : 0 < α) (m : ℕ) :
    0 ≤ (∫ t in (0 : ℝ)..1, realKernel α m t) ∧
      (∫ t in (0 : ℝ)..1, realKernel α m t) ≤ 1 / (m + 1 : ℝ) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hc : IntervalIntegrable (realKernel α m) MeasureTheory.volume 0 1 :=
    (continuousOn_realKernel α m).intervalIntegrable_of_Icc h01
  refine ⟨intervalIntegral.integral_nonneg h01
    (fun t ht => (realKernel_bounds α hα m t ht.1).1), ?_⟩
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, t ^ m :=
      intervalIntegral.integral_mono_on h01 hc ((continuous_id.pow m).intervalIntegrable 0 1)
        (fun t ht => (realKernel_bounds α hα m t ht.1).2)
    _ = _ := by simp [integral_pow]

private lemma norm_integral_rayKernel_le (α : ℝ) (hα : 0 < α) (m : ℕ) (x : ℂ)
    (hx : ‖x‖ = 1) (hu : 0 < ‖1 + x‖) :
    ‖∫ t in (0 : ℝ)..1, rayKernel α m x t‖ ≤
      (‖1 + x‖ / 2) ^ (-α - 1) * ∫ t in (0 : ℝ)..1, realKernel α m t := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let u : ℝ := ‖1 + x‖ / 2
  have hu' : 0 < u := by dsimp [u]; positivity
  have hc := continuousOn_rayKernel α m x hx hu
  have hreal := continuousOn_realKernel α m
  refine (intervalIntegral.norm_integral_le_integral_norm h01).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on h01 (hc.norm.intervalIntegrable_of_Icc h01)
    ((continuousOn_const.mul hreal).intervalIntegrable_of_Icc h01) (fun t ht => ?_)
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos hu' (by have := ht.1; positivity))
    (ray_norm_bound x hx t ht.1) (by linarith : -α - 1 ≤ 0)
  rw [Real.mul_rpow hu'.le (by have := ht.1; positivity)] at h
  have hexp : -(α : ℂ) - 1 = ((-α - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [rayKernel, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hexp,
    Complex.norm_cpow_real, realKernel]
  calc
    _ ≤ t ^ m * (u ^ (-α - 1) * (1 + t) ^ (-α - 1)) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg ht.1 m)
    _ = _ := by ring

private lemma bound_away_from_neg_one (α : ℝ) (hα : 0 < α) (hα' : α < 1) (x : ℂ)
    (hx : ‖x‖ = 1) (n : ℕ) (hfar : 2 < (2 * n + 1 : ℕ) * ‖x + 1‖) :
    ‖brannanCoeff α x (2 * n + 1)‖ ≤ ‖brannanCoeff α 1 (2 * n + 1)‖ := by
  let m := 2 * n + 1
  let u : ℝ := ‖1 + x‖ / 2
  let c : ℝ := lastCoeff α m
  let J : ℝ := ∫ t in (0 : ℝ)..1, realKernel α m t
  have hc : 0 ≤ c ∧ c ≤ α := lastCoeff_bounds α hα hα' n
  have hJ : 0 ≤ J ∧ J ≤ 1 / (m + 1 : ℝ) := integral_realKernel_bounds α hα m
  have hfar' : 1 ≤ (m : ℝ) * u := by
    change 2 < (m : ℝ) * ‖x + 1‖ at hfar
    dsimp [u]
    rw [add_comm (1 : ℂ) x]
    linarith
  have hx' : 0 < ‖1 + x‖ := by
    by_contra! hz
    dsimp [u] at hfar'
    have := norm_nonneg (1 + x)
    have hz' : ‖1 + x‖ = 0 := by linarith
    simp [hz'] at hfar'
    linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := by
    have h := norm_add_le (1 : ℂ) x
    simp only [norm_one, hx] at h
    dsimp [u]
    linarith
  have hratio : 1 / (m + 1 : ℝ) ≤ u := by
    apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mpr
    nlinarith
  have hcJ : c * J / u ≤ α := by
    apply (div_le_iff₀ hu).mpr
    exact (mul_le_mul hc.2 (hJ.2.trans hratio) hJ.1 hα.le)
  have hscalar : u ^ α + c * J / u ≤ 1 + c * J := by
    have h := Real.geom_mean_le_arith_mean2_weighted hα.le (sub_nonneg.mpr hα'.le)
      hu.le (zero_le_one : (0 : ℝ) ≤ 1) (by ring : α + (1 - α) = 1)
    simp only [Real.one_rpow, mul_one] at h
    have hh := mul_le_mul_of_nonneg_left hcJ (sub_nonneg.mpr hu₁)
    rw [sub_mul, one_mul, mul_div_cancel₀ (c * J) hu.ne'] at hh
    linarith
  have hnorm := norm_integral_rayKernel_le α hα m x hx hx'
  have hcast : (∫ t in (0 : ℝ)..1, rayKernel α m 1 t) =
      (J : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    exact rayKernel_one α m t ht.1
  have hnorm₁ : ‖brannanCoeff α 1 m‖ = (2 : ℝ) ^ α * (1 + c * J) := by
    have hnonneg : 0 ≤ 1 + c * J := add_nonneg zero_le_one (mul_nonneg hc.1 hJ.1)
    have he : (1 : ℂ) + (lastCoeff α m : ℂ) * (J : ℂ) = ((1 + c * J : ℝ) : ℂ) := by
      simp [c]
    rw [coeff_integral α m 1 (by simp) (by norm_num), hcast, norm_mul, Complex.norm_cpow_real,
      one_pow, mul_one, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    norm_num
  have hu_pow : u ^ α * u ^ (-α - 1) = u⁻¹ := by
    have hexp : α + (-α - 1) = -1 := by ring
    rw [← Real.rpow_add hu (α) (-α - 1)]
    rw [hexp, Real.rpow_neg_one]
  rw [hnorm₁, coeff_integral α m x hx hx', norm_mul, Complex.norm_cpow_real]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  simp only [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hx, one_pow,
    mul_one]
  rw [abs_of_nonneg hc.1]
  change ‖1 + x‖ ^ α * (1 + c * ‖∫ t in (0 : ℝ)..1, rayKernel α m x t‖) ≤ _
  have hbase : ‖1 + x‖ = 2 * u := by dsimp [u]; ring
  rw [hbase, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hu.le]
  calc
    _ ≤ (2 : ℝ) ^ α * u ^ α * (1 + c * (u ^ (-α - 1) * J)) := by
      gcongr
      exact hc.1
    _ = (2 : ℝ) ^ α * (u ^ α + c * J / u) := by
      rw [div_eq_mul_inv, ← hu_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscalar (by positivity)

/--
Resolved true: Brannan's conjecture for `β = 1` holds for every odd index (Barnard and Richards,
after the aggregate proof of Jayatilake, Szász and Deniz–Çağlar–Szász), so `|A_{2n+1}(x)| ≤
|A_{2n+1}(1)|` for `0 < α < 1`, `|x| = 1` and all `n ≥ 1`. Source: W. K. Hayman and E. F. Lingham,
Research Problems in Function Theory, Fiftieth Anniversary Edition (2019), arXiv:1809.07200, Problem
5.44 (D. A. Brannan); resolution: R. W. Barnard and K. C. Richards, A direct proof of Brannan's
conjecture for β = 1, J. Math. Anal. Appl. 493 (2021), 124534, DOI 10.1016/j.jmaa.2020.124534;
earlier aggregate proof: U. C. Jayatilake, Complex Var. Elliptic Equ. 58 (2013) 685-694 (odd n ≤
51), R. Szász, Mediterr. J. Math. 17 (2020) 38, and E. Deniz, M. Çağlar and R. Szász, The final step
in a proof of Brannan's conjecture for β = 1, J. Math. Anal. Appl. 487 (2020) 124001, as summarized
in T. M. Dunster, The general Brannan coefficient conjecture I: Watson-lemma approximations, Anal.
Appl. (2026), DOI 10.1142/S0219530526500636, arXiv:2602.15308, abstract and §1: for β = 1 and α ∈
(0, 1) the conjecture 'has recently been proven for all odd integers n ≥ 5 by a number of authors in
aggregate', and Barnard and Richards 'provided a fully direct analytic proof for β = 1 valid for all
positive odd n', https://doi.org/10.1016/j.jmaa.2020.124534.
-/
public theorem brannanOddCoefficientBound_holds : brannanOddCoefficientBound := by
  intro α hα hα' x hx n _
  by_cases hnear : (2 * n + 1 : ℕ) * ‖x + 1‖ ≤ 2
  · exact bound_near_neg_one α hα hα' x hx n hnear
  · exact bound_away_from_neg_one α hα hα' x hx n (lt_of_not_ge hnear)

end MathlibExt.Analysis.BrannanCoefficientAMR22Problem5044Wanted
