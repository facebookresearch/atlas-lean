/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.GcdSumMeanPow
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.NumberTheory.LSeries.PerronLogPower
import MathlibExt.NumberTheory.LSeries.ZetaMomentBounds
import MathlibExt.NumberTheory.ShiftedZetaMoments.ZetaDisks
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Mean square of the error in the moments of the mean gcd-sum function

Assume the Riemann hypothesis and let `k ≥ 2` be a natural number. For the `k`th power of the
mean gcd-sum function, continue the Dirichlet series divided by its argument meromorphically
to the line `b = 1/2 - δ` with `δ = 1/(2·2^k)`. The doubled argument stays to the right of
the critical line. At `2s = 1` we use the entire regularization of zeta, so the reciprocal
extends with value zero. On `Re s = b` there is a constant `R ≥ 0` such that for `|Im s| ≥ 1`,
`‖ζ(s)‖ ≤ R |Im s|^δ ‖ζ(1-s)‖`. Raising this bound to the power `2^k` gives the height
factor `|Im s|^(1/2)`.
-/

open Complex Polynomial Set

namespace MetaMathlibExt

private lemma gcdSumMean_moment_partial_bound (k n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, ‖((gcdSumMean j ^ k : ℝ) : ℂ)‖ ≤
      (n : ℝ) ^ (((k : ℝ) + 2) - 1) := by
  have hj (j : ℕ) (h : j ∈ Finset.Icc 1 n) : ‖gcdSumMean j‖ ≤ (n : ℝ) := by
    obtain ⟨hj, hjn⟩ := Finset.mem_Icc.mp h
    have hj₀ : 0 < j := hj
    rw [gcdSumMean, Real.norm_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < (j : ℝ))).mpr
    calc
      _ ≤ ∑ _i ∈ Finset.Icc 1 j, (n : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact_mod_cast (Nat.gcd_le_right i hj₀).trans hjn
      _ = _ := by simp [Nat.card_Icc, mul_comm]
  calc
    _ ≤ ∑ _j ∈ Finset.Icc 1 n, (n : ℝ) ^ k := by
      refine Finset.sum_le_sum fun j h => ?_
      rw [norm_real, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hj j h) k
    _ = _ := by
      rw [show (k : ℝ) + 2 - 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      simp [Nat.card_Icc, pow_succ, mul_comm]

private lemma gcdSumMean_eta_one_le (k : ℕ) :
    1 ≤ ((4 : ℝ) ^ k - 3 ^ k - ((2 ^ k).choose 2 : ℕ)) / 2 ^ k + 1 / 2 ^ (k + 1) + 1 := by
  have h : 2 * (3 : ℝ) ^ k ≤ 4 ^ k + 2 ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hl : (2 : ℝ) ^ k ≤ 4 ^ k := by gcongr; norm_num
      rw [pow_succ, pow_succ, pow_succ]
      linarith
  have hsq : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hn : 0 ≤ (4 : ℝ) ^ k - 3 ^ k - ((2 ^ k).choose 2 : ℕ) := by
    rw [Nat.cast_choose_two]
    push_cast
    nlinarith
  exact le_add_of_nonneg_left (add_nonneg (div_nonneg hn (by positivity)) (by positivity))

private lemma lseries_bound {h : ℕ → ℂ} {b : ℝ} (hh : LSeriesSummable h b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, b ≤ s.re → ‖LSeries h s‖ ≤ B := by
  exact ⟨_, tsum_nonneg (fun _ => norm_nonneg _), fun s hs =>
    MathlibExt.NumberTheory.ShiftedZetaMoments.norm_LSeries_le_of_re_le hh
      (z := s) (by simpa using hs)⟩

private lemma regular_factor {h : ℕ → ℂ} {b : ℝ} (hRH : RiemannHypothesis)
    (hb : 3 / 8 ≤ b) (hh : ∀ s : ℂ, 1 / 3 < s.re → LSeriesSummable h s)
    (d a : ℕ) (s : ℂ) (hs : b ≤ s.re) :
    DifferentiableAt ℂ (fun z => riemannZeta₁ z ^ d * LSeries h z *
      ((2 * z - 1) * (riemannZeta₁ (2 * z))⁻¹) ^ a / z) s := by
  have hs₀ : s ≠ 0 := by rintro rfl; norm_num at hs; linarith
  have hn := riemannZeta₁_ne_zero_of_riemannHypothesis hRH (s := 2 * s) (by simp; linarith)
  have ht := hh (((17 : ℝ) / 48 : ℝ) : ℂ) (by norm_num)
  have hd : DifferentiableAt ℂ (LSeries h) s := by
    refine (LSeries_hasDerivAt (f := h) (s := s) ?_).differentiableAt
    refine lt_of_le_of_lt ht.abscissaOfAbsConv_le ?_
    rw [ofReal_re]
    exact_mod_cast (show (17 : ℝ) / 48 < s.re by linarith)
  fun_prop (disch := assumption)

private lemma left_edge {s : ℂ} {t B C E : ℝ} {z : ℂ} (ht : 0 < t) (hs : t ≤ ‖s‖)
    (hh : ‖z‖ ≤ B) {x : ℂ} (hx : ‖x‖ ^ 2 ≤ C * t * E) :
    t * ‖x * z / s‖ ^ 2 ≤ C * B ^ 2 * E := by
  rw [norm_div, norm_mul, div_pow, mul_pow]
  calc
    _ ≤ t * (‖x‖ ^ 2 * ‖z‖ ^ 2 / t ^ 2) := by gcongr
    _ ≤ t * (C * t * E * B ^ 2 / t ^ 2) := by
      have := (sq_nonneg _).trans hx
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul hx (pow_le_pow_left₀ (norm_nonneg _) hh 2) (sq_nonneg _) this)
          (sq_nonneg _)) ht.le
    _ = _ := by field_simp

/-- **Mean square of the error term for gcd-sum moments under RH.** Let
$A(n) = \frac{1}{n} \sum_{m=1}^{n} \gcd(m, n)$ be the mean gcd-sum function. Assume the Riemann
Hypothesis and let $k \ge 2$ be an integer. Then there is a real polynomial $P$ with the following
property. Write $E(u) = \sum_{1 \le n \le u} A(n)^k - u P(\log u)$ for real $u$. For every real
$\eta$ with $\frac{1}{2^k}\left(4^k - 3^k - \binom{2^k}{2}\right) + \frac{1}{2^{k+1}} + 1 \le \eta$
there are real constants $C$ and $T_0$ such that for all real $T \ge T_0$,
$$\int_1^T E(u)^2 \, du \le C \, T^{2 - 1/2^k} \exp\left(\frac{2 \eta \log T}{\log \log T}\right).$$

The hypothesis, Mathlib's `RiemannHypothesis`, has a Lean proof outside this library (the theorem
`riemannHypothesis` of Levent Alpöge's Lean library of 20 November 2026, mirrored on branch
`original` of https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f).

Source: Isao Kiuchi and Yuki Tsuruta, *Mean Square Estimates for GCD-Sum Functions*, INTEGERS 25
(2025), Article A53, Theorem 1 (`integers-2025-A53-thm-1`); L. Alpöge, Lean library of 20 November
2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean
proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026),
Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis,
joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
public theorem gcdSumMean_pow_error_sq_integral_le (hRH : RiemannHypothesis) (k : ℕ)
    (hk : 2 ≤ k) :
    ∃ P : ℝ[X], ∀ η : ℝ,
      ((4 : ℝ) ^ k - 3 ^ k - ((2 ^ k).choose 2 : ℕ)) / 2 ^ k + 1 / 2 ^ (k + 1) + 1 ≤ η →
      ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        ∫ u in (1 : ℝ)..T,
            (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, gcdSumMean n ^ k - u * P.eval (Real.log u)) ^ 2 ≤
          C * T ^ (2 - 1 / (2 : ℝ) ^ k) *
            Real.exp (2 * η * Real.log T / Real.log (Real.log T)) := by
  let d : ℕ := 2 ^ k
  let a : ℕ := 4 ^ k - 3 ^ k - d.choose 2
  let δ : ℝ := 1 / (2 * d)
  let b : ℝ := 1 / 2 - δ
  let c : ℝ := k + 2
  have hd : (4 : ℝ) ≤ d := by
    have h : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact_mod_cast h
  have hd₀ : (0 : ℝ) < d := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 / 8 := by
    unfold δ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδd : δ * d = 1 / 2 := by unfold δ; field_simp
  have hb : 3 / 8 ≤ b := by unfold b; linarith
  have hb₁ : b < 1 := by unfold b; linarith
  have hc : 1 < c := by unfold c; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  obtain ⟨g, h, _, hh, hfactor⟩ := LSeries_gcdSumMean_pow_eq_riemannZeta_pow_mul k
  let A (n : ℕ) : ℝ := gcdSumMean n ^ k
  let H (s : ℂ) := LSeries h s
  let Z (s : ℂ) := ((2 * s - 1) * (riemannZeta₁ (2 * s))⁻¹) ^ a
  let F (s : ℂ) := riemannZeta s ^ d * H s * Z s / s
  let G (s : ℂ) := riemannZeta₁ s ^ d * H s * Z s / s
  have hg (s : ℂ) (hs : s.re ∈ Icc b c) : DifferentiableAt ℂ G s :=
    regular_factor hRH hb hh d a s hs.1
  have he (s : ℂ) (hs : s ≠ 1) : F s = G s / (s - 1) ^ d := by
    dsimp only [F, G]
    rw [riemannZeta_eq_inv_sub_mul hs, mul_pow, inv_pow]
    ring
  have hid (s : ℂ) (hs : 2 * s ≠ 1) :
      F s = riemannZeta s ^ d * (riemannZeta (2 * s))⁻¹ ^ a * H s / s := by
    dsimp only [F, Z]
    rw [inv_riemannZeta_eq_sub_mul_of_ne_one hs, mul_right_comm]
  have heq (s : ℂ) (hs : s.re = c) : F s = LSeries (fun n => (A n : ℂ)) s / s := by
    have h₂ : 1 < (2 * s).re := by simp [hs]; linarith
    have hn : 2 * s ≠ 1 := fun e => by rw [e, one_re] at h₂; exact lt_irrefl _ h₂
    have hz := riemannZeta_ne_zero_of_one_lt_re h₂
    obtain ⟨h₁, h₂'⟩ := hfactor s (hs.symm ▸ hc)
    rw [hid s hn]
    dsimp only [A, H, d, a]
    rw [h₁, ← h₂', inv_pow]
    field_simp
  have ha : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, ‖(A j : ℂ)‖ ≤ (n : ℝ) ^ (c - 1) :=
    gcdSumMean_moment_partial_bound k
  have hsum : LSeriesSummable (fun n => (A n : ℂ)) (c : ℂ) := by
    apply LSeriesSummable_of_sum_norm_bigO (r := c - 1) _ (by linarith) (by simp)
    apply Asymptotics.isBigO_of_le
    intro n
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ∑ j ∈ Finset.Icc 1 n, ‖(A j : ℂ)‖)]
    exact (ha n).trans (Real.le_norm_self _)
  obtain ⟨B, hB, hright⟩ := lseries_bound hsum
  have hr (s : ℂ) (hs : s.re = c) (ht : 1 ≤ |s.im|) : ‖F s‖ ≤ B / |s.im| := by
    rw [heq s hs, norm_div]
    exact div_le_div₀ hB (hright s hs.ge) (by linarith) (abs_im_le_norm s)
  obtain ⟨L, hL, hH⟩ := lseries_bound (hh (b : ℂ) (by rw [ofReal_re]; linarith))
  have h2 (s : ℂ) (ht : 1 ≤ |s.im|) : 2 * s ≠ 1 := by
    intro h₁
    have h₀ := congrArg im h₁
    simp at h₀
    norm_num [h₀] at ht
  obtain ⟨J, R, U, hJ, hpoly⟩ := exists_zeta_moment_strip_bound hRH c d a
  have hp (s : ℂ) (hs : s.re ∈ Icc b c) (ht : max U 1 ≤ |s.im|) :
      ‖F s‖ ≤ J * L * |s.im| ^ R := by
    obtain ⟨hu, ht₁⟩ := max_le_iff.mp ht
    rw [hid s (h2 s ht₁), norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
    refine (div_le_self (by positivity) (ht₁.trans (abs_im_le_norm s))).trans ?_
    rw [mul_right_comm J]
    exact mul_le_mul (hpoly s (hb.trans hs.1) hs.2 hu) (hH s hs.1) (norm_nonneg _) (by positivity)
  obtain ⟨C, K, θ, hC, hK, _, hθ, hz⟩ := exists_zeta_moment_left_bound hRH hδ hδ₁ d a hδd
  have hl (s : ℂ) (Y : ℝ) (hs : s.re = b) (ht : 4 ≤ |s.im|) (hy : 2 * |s.im| ≤ Y) :
      |s.im| * ‖F s‖ ^ 2 ≤ C * L ^ 2 * Real.exp (K * Real.log Y ^ θ) := by
    rw [hid s (h2 s (by linarith))]
    apply left_edge (by linarith) (abs_im_le_norm s) (hH s hs.ge)
    rw [norm_mul, norm_pow, norm_pow]
    exact hz s Y hs ht hy
  obtain ⟨P, hP⟩ := Perron.exists_mean_square_log_power (a := A) (by linarith : 0 < b) hb₁
    hc hB hK (by positivity : 0 ≤ C * L ^ 2) hθ ha hg he hp hr heq hl
  refine ⟨P, fun η hη => ?_⟩
  have hpow : 2 * b + 1 = 2 - 1 / (2 : ℝ) ^ k := by
    have h : (d : ℝ) = (2 : ℝ) ^ k := by simp [d]
    rw [← h]
    unfold b δ
    field_simp
    ring
  rw [← hpow]
  exact hP η ((gcdSumMean_eta_one_le k).trans hη)

end MetaMathlibExt
