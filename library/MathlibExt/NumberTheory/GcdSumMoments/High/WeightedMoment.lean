/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GcdSumMoments.High.HighZetaBlocks
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# A weighted zeta moment for the left side of the Perron rectangle

For an integer `p ≥ 16` and `0 < b < 1` with `p(1-b) = 24/7`, there exists a constant
`B > 0` such that for all `Y ≥ 1` and `K ≥ 0`, the integral over `[-Y,Y]` of any complex
function satisfying `|f(t)| ≤ K |ζ(b+it)|^p / |b+it|` for every real `t` has modulus
at most `K B (1 + log Y)^(p+72)`.
-/

namespace MetaMathlibExt

open Real MeasureTheory intervalIntegral
open Complex (I)
open scoped ComplexConjugate

private lemma sum_dyadic {f : ℝ → ℝ} (hf : Continuous f) (hf' : ∀ t, 0 ≤ f t)
    {A : ℝ} (ha : 0 < A) (q : ℕ)
    (h : ∀ U : ℝ, 1 ≤ U → (∫ t in U / 2..U, f t) ≤ A * (1 + log U) ^ q)
    {Y : ℝ} (hy : 1 ≤ Y) :
    (∫ t in (0 : ℝ)..Y, f t) ≤
      ((∫ t in (0 : ℝ)..1, f t) + 2 * A * 2 ^ q) * (1 + log Y) ^ (q + 1) := by
  have hy₀ := zero_lt_one.trans_le hy
  have hl := log_nonneg hy
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hy (by norm_num : (1 : ℝ) < 2)
  have h₂ := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
  rw [log_inv] at h₂
  have hnum : (n : ℝ) + 1 ≤ 2 * (1 + log Y) := by
    have ht := log_le_log (by positivity) hn
    rw [log_pow] at ht
    linarith [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ log 2 by linarith) (Nat.cast_nonneg n)]
  have hbound (m : ℕ) (hm : m ≤ n + 1) :
      (∫ t in (0 : ℝ)..2 ^ m, f t) ≤
        (∫ t in (0 : ℝ)..1, f t) + m * (A * (2 * (1 + log Y)) ^ q) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hp : 1 ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have hu : (2 : ℝ) ^ (m + 1) ≤ 2 * Y := by
        rw [pow_succ', mul_comm 2 Y, mul_comm 2]
        gcongr
        exact (pow_le_pow_right₀ (by norm_num) (by omega : m ≤ n)).trans hn
      have hlog : 1 + log (2 ^ (m + 1)) ≤ 2 * (1 + log Y) := by
        have ht := log_le_log (by positivity) hu
        rw [log_mul (by norm_num) hy₀.ne'] at ht
        linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hs := h _ hp
      rw [show (2 : ℝ) ^ (m + 1) / 2 = 2 ^ m by rw [pow_succ]; ring] at hs
      rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 (2 ^ m))
        (hf.intervalIntegrable _ _), Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      apply add_le_add (ih (by omega)) (hs.trans _)
      have := log_nonneg hp
      gcongr
  apply le_trans (integral_mono_interval le_rfl hy₀.le hn'.le
    (Filter.Eventually.of_forall hf') (hf.intervalIntegrable _ _))
  refine (hbound (n + 1) le_rfl).trans ?_
  rw [Nat.cast_succ, add_mul _ (2 * A * 2 ^ q)]
  apply add_le_add
  · exact le_mul_of_one_le_right (integral_nonneg zero_le_one (fun t _ => hf' t))
      (one_le_pow₀ (by linarith))
  · apply le_trans (mul_le_mul_of_nonneg_right hnum (by positivity))
    rw [mul_pow, pow_succ]
    exact le_of_eq (by ring)

/-- **A weighted zeta moment.** For integer $p\ge16$ and $0<b<1$ with $p(1-b)=24/7$,
there is $B>0$ such that for $Y\ge1$, $K\ge0$ and any $f:\mathbb R\to\mathbb C$ satisfying
$|f(t)|\le K|\zeta(b+it)|^p/|b+it|$ for every real $t$, the integral of $f$ from $-Y$ to
$Y$ has modulus at most $KB(1+\log Y)^{p+72}$. The integral is zero by convention if
$f$ is not interval integrable. -/
public theorem integral_le_of_norm_le_zeta_moment {p : ℕ} (hp : 16 ≤ p)
    {b : ℝ} (hb : 0 < b) (hb' : b < 1) (hbp : (1 - b) * p = 24 / 7) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Y K : ℝ}, 1 ≤ Y → 0 ≤ K → ∀ f : ℝ → ℂ,
      (∀ t : ℝ, ‖f t‖ ≤ K * (‖riemannZeta (b + t * I)‖ ^ p / ‖(b : ℂ) + t * I‖)) →
      ‖∫ t in -Y..Y, f t‖ ≤ K * (B * (1 + log Y) ^ (p + 72)) := by
  obtain ⟨A, ha, hA⟩ := integral_riemannZeta_high_moment_le hp hb hb' hbp
  let g := fun t : ℝ => ‖riemannZeta (b + t * I)‖ ^ p
  let v := fun t : ℝ => g t / ‖(b : ℂ) + t * I‖
  have hg : Continuous g := by
    refine Continuous.pow (Continuous.norm (continuous_iff_continuousAt.mpr fun t => ?_)) _
    have hne : (b : ℂ) + t * I ≠ 1 := by
      intro h
      have : b = 1 := by simpa using congrArg Complex.re h
      linarith
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun x : ℝ => b + x * I) (by fun_prop)
  have hv : Continuous v := by
    refine hg.div (by fun_prop) fun t => norm_ne_zero_iff.mpr fun h => ?_
    have : b = 0 := by simpa using congrArg Complex.re h
    linarith
  have hv' (t) : 0 ≤ v t := by unfold v g; positivity
  have he (t : ℝ) : v (-t) = v t := by
    have he' : (b : ℂ) + ↑(-t) * I = conj ((b : ℂ) + t * I) := by simp
    simp only [v, g, he', riemannZeta_conj, Complex.norm_conj]
  have hdy (U : ℝ) (hu : 1 ≤ U) : (∫ t in U / 2..U, v t) ≤ 2 * A * (1 + log U) ^ (p + 71) := by
    have hu₀ := zero_lt_one.trans_le hu
    trans ∫ t in U / 2..U, g t / (U / 2)
    · apply integral_mono_on (by linarith) (hv.intervalIntegrable _ _)
        ((hg.div_const _).intervalIntegrable _ _)
      intro t ht
      have hle : U / 2 ≤ ‖(b : ℂ) + t * I‖ := ht.1.trans <| by
        simpa using Complex.im_le_norm ((b : ℂ) + t * I)
      unfold v g
      gcongr
    rw [intervalIntegral.integral_div, div_le_iff₀ (by positivity)]
    exact (hA U hu).trans (le_of_eq (by ring))
  have h0 := integral_nonneg (μ := volume) (f := v) zero_le_one fun t _ => hv' t
  refine ⟨2 * ((∫ t in (0 : ℝ)..1, v t) + 2 * (2 * A) * 2 ^ (p + 71)), by positivity,
    fun {Y K} hy hk f hf => ?_⟩
  have hbound := sum_dyadic hv hv' (by positivity : 0 < 2 * A) _ hdy hy
  have hneg : (∫ t in -Y..0, v t) = ∫ t in (0 : ℝ)..Y, v t := by
    simpa only [he, neg_zero] using (integral_comp_neg (a := 0) (b := Y) v).symm
  refine (norm_integral_le_of_norm_le (by linarith) (Filter.Eventually.of_forall
    fun t _ => hf t) ((continuous_const.mul hv).intervalIntegrable _ _)).trans ?_
  change (∫ t in -Y..Y, K * v t) ≤ _
  rw [intervalIntegral.integral_const_mul,
    ← integral_add_adjacent_intervals (hv.intervalIntegrable (-Y) 0)
    (hv.intervalIntegrable _ _), hneg, ← two_mul, mul_assoc 2]
  gcongr

end MetaMathlibExt
