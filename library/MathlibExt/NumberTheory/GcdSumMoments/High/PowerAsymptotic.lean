/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GcdSumMoments.High.GcdPowerContour
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Higher moments of the mean gcd-sum function

For every integer `k ≥ 5` there is a real polynomial `P` giving the main term `x P(log x)`
for the moment of order `k`. The same polynomial works for every `ε > 0` in the error
estimate. The mean value theorem controls the change from the half-integer cutoff to `x`.
-/

namespace MetaMathlibExt

open Filter Asymptotics Polynomial Real

private lemma small_log_polynomial (P : ℝ[X]) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ‖P.eval (log x)‖ ≤ x ^ δ := by
  have h : (fun x : ℝ => P.eval (log x)) =o[atTop] fun x => x ^ δ := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.add hq
    | monomial n a =>
      simpa only [eval_monomial, rpow_natCast] using
        (isLittleO_log_rpow_rpow_atTop (n : ℝ) hδ).const_mul_left a
  filter_upwards [h.def zero_lt_one, eventually_ge_atTop 0] with x hx hx'
  rwa [one_mul, Real.norm_of_nonneg (rpow_nonneg hx' δ)] at hx

private lemma move_cutoff (P : ℝ[X]) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ w : ℝ, |w - x| ≤ 1 →
      ‖w * P.eval (log w) - x * P.eval (log x)‖ ≤ (2 * x) ^ δ := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (small_log_polynomial (P + P.derivative) hδ)
  filter_upwards [eventually_ge_atTop (a + 1), eventually_ge_atTop 2] with x hxa hx
  intro w hw
  let f := fun y : ℝ => y * P.eval (log y)
  let g := fun y : ℝ => (P + P.derivative).eval (log y)
  have hd (y : ℝ) (hy : y ∈ Set.Icc (x - 1) (2 * x)) :
      HasDerivWithinAt f (g y) (Set.Icc (x - 1) (2 * x)) y := by
    have hy' : 0 < y := by linarith [hy.1]
    apply HasDerivAt.hasDerivWithinAt
    refine ((hasDerivAt_id' y).fun_mul ((P.hasDerivAt _).comp y
      (Real.hasDerivAt_log hy'.ne'))).congr_deriv ?_
    rw [show g y = _ from eval_add]
    field_simp
    rfl
  have hbound (y : ℝ) (hy : y ∈ Set.Icc (x - 1) (2 * x)) : ‖g y‖ ≤ (2 * x) ^ δ :=
    (ha y (by linarith [hy.1])).trans (rpow_le_rpow (by linarith [hy.1]) hy.2 hδ.le)
  have hx' : x ∈ Set.Icc (x - 1) (2 * x) := ⟨by linarith, by linarith⟩
  have hw' : w ∈ Set.Icc (x - 1) (2 * x) := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hw
    exact ⟨by linarith, by linarith⟩
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound hx' hw'
  exact h.trans (mul_le_of_le_one_right (rpow_nonneg (by linarith) _) hw)

private lemma transfer_half_integer {F : ℕ → ℝ} {P : ℝ[X]} {A b ε d : ℝ} {q : ℕ}
    (ha : 0 < A) (hb : 0 < b) (he : 0 < ε) (hd : b + ε ≤ d)
    (h : ∀ᶠ w : ℝ in atTop, ∀ N : ℕ, w = N + 1 / 2 →
      |F N - w * P.eval (log w)| ≤ A * w ^ b * (1 + log w) ^ q) :
    (fun x : ℝ => F ⌊x⌋₊ - x * P.eval (log x)) =O[atTop] fun x => x ^ d := by
  have hδ := add_pos hb he
  obtain ⟨a, ha'⟩ := eventually_atTop.mp (h.and (small_log_polynomial ((1 + X) ^ q) he))
  refine isBigO_iff.mpr ⟨(A + 1) * 2 ^ (b + ε), ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (a + 1), move_cutoff P hδ]
    with x hx hxa hm
  let w : ℝ := ⌊x⌋₊ + 1 / 2
  have hx' := Nat.floor_le (by linarith : 0 ≤ x)
  have hx'' := Nat.lt_floor_add_one x
  have hw : |w - x| ≤ 1 := by unfold w; rw [abs_le]; constructor <;> linarith
  have hw' : 0 < w := by unfold w; positivity
  obtain ⟨hf, hg⟩ := ha' w (by unfold w; linarith)
  simp only [eval_pow, eval_add, eval_one, eval_X, Real.norm_eq_abs] at hg
  have h₁ := (hf ⌊x⌋₊ rfl).trans <| mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans hg) (by positivity : 0 ≤ A * w ^ b)
  rw [mul_assoc, ← rpow_add hw'] at h₁
  have h₂ : w ^ (b + ε) ≤ (2 * x) ^ (b + ε) :=
    rpow_le_rpow hw'.le (by unfold w; linarith) hδ.le
  have hx₀ : 0 ≤ x := by linarith
  calc
    _ ≤ ‖F ⌊x⌋₊ - w * P.eval (log w)‖ + ‖w * P.eval (log w) - x * P.eval (log x)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A * (2 * x) ^ (b + ε) + (2 * x) ^ (b + ε) :=
      add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₂ ha.le)) (hm w hw)
    _ = (A + 1) * 2 ^ (b + ε) * x ^ (b + ε) := by
      rw [Real.mul_rpow (by norm_num) hx₀]
      ring
    _ ≤ _ := by
      rw [Real.norm_of_nonneg (rpow_nonneg hx₀ d)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith) hd)
        (by positivity)

/-- **Asymptotic formula for the higher moments of the mean gcd-sum function.** For $n \ge 1$ let
$A(n) = \frac{1}{n} \sum_{j=1}^{n} \gcd(j, n)$ be the mean gcd-sum function, and let $k \ge 5$ be
an integer. There is a real polynomial $P$ such that for every $\varepsilon > 0$, as
$x \to \infty$,

$$\sum_{1 \le n \le x} A(n)^k = x P(\log x) +
O_{k,\varepsilon}\left(x^{1 + 2\varepsilon - 42/(13 \cdot 2^k - 9)}\right).$$

Source: M. S. Datt, Ekta Soni, and A. Sankaranarayanan, *On the Asymptotic Formula for the
Gcd-Sum Function*, INTEGERS 26 (2026), Article A70, Theorem 4 (`integers-2026-A70-thm-4`). -/
public theorem sum_gcdSumMean_pow_asymptotic (k : ℕ) (hk : 5 ≤ k) :
    ∃ P : ℝ[X], ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gcdSumMean n ^ k - x * P.eval (Real.log x))
        =O[atTop] fun x => x ^ (1 + 2 * ε - 42 / (13 * 2 ^ k - 9)) := by
  have hp : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k)
  have hp' : (16 : ℝ) ≤ 2 ^ k := by exact_mod_cast hp
  let b := 1 - 24 / (7 * (2 : ℝ) ^ k)
  have hb : 1 / 2 < b := by
    unfold b
    rw [lt_sub_comm, div_lt_iff₀ (by positivity)]
    linarith
  have hb' : b < 1 := sub_lt_self _ (by positivity)
  have hbp : (1 - b) * (2 : ℝ) ^ k = 24 / 7 := by
    unfold b
    field_simp
    ring
  obtain ⟨P, A, ha, h⟩ := exists_gcdSumMean_pow_half_integer_bound k hp hb hb' hbp
  refine ⟨P, fun ε he => transfer_half_integer ha (by linarith : 0 < b) he ?_ h⟩
  have hle : 42 / (13 * (2 : ℝ) ^ k - 9) ≤ 24 / (7 * 2 ^ k) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  unfold b
  linarith

/-- **Asymptotic formula for the fourth moment of the mean gcd-sum function.** For $n \ge 1$ let
$A(n) = \frac{1}{n} \sum_{j=1}^{n} \gcd(j, n)$ be the mean gcd-sum function. There is a real
polynomial $P$ such that for every $\varepsilon > 0$, as $x \to \infty$,

$$\sum_{1 \le n \le x} A(n)^4 = x P(\log x) + O_\varepsilon\left(x^{157/199 + \varepsilon}\right).$$

Source: M. S. Datt, Ekta Soni, and A. Sankaranarayanan, *On the Asymptotic Formula for the
Gcd-Sum Function*, INTEGERS 26 (2026), Article A70, Theorem 3 (`integers-2026-A70-thm-3`). -/
public theorem sum_gcdSumMean_pow_four_asymptotic :
    ∃ P : ℝ[X], ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gcdSumMean n ^ 4 - x * P.eval (Real.log x))
        =O[atTop] fun x => x ^ (157 / 199 + ε) := by
  obtain ⟨P, A, ha, h⟩ := exists_gcdSumMean_pow_half_integer_bound 4 (by decide)
    (b := 11 / 14) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨P, fun ε he => transfer_half_integer ha (by norm_num : (0 : ℝ) < 11 / 14) he ?_ h⟩
  linarith

end MetaMathlibExt
