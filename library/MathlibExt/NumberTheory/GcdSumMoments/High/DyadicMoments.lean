/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.TwistedFourthMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# High moments from three short polynomial estimates

Take integers `M ≥ 1` and `p ≥ 16`, with `M ≤ X`, `0 ≤ U ≤ X`, `K,Q ≥ 1` and `M^4 ≤ X Q^7`.
Suppose the coefficients satisfy `n |cₙ|² ≤ 2/M` for `1 ≤ n ≤ 2M`, and the modulus `W`
of the corresponding Dirichlet polynomial satisfies `W ≤ 1` and `Q W² ≤ K` on `[U/2,U]`.
Apply the mean square inequality to a power chosen according to the length and use
pointwise cancellation for the remaining factors of the moment of order `p`.
-/

namespace MetaMathlibExt.DirichletPolynomial

open Real

-- Seven times the target exponent is 24. The cases correspond to the fourth, sixth
-- and eighth moments, respectively.
private lemma select_moment {M X Q : ℝ} (hm : 1 ≤ M) (hx : 1 ≤ X) (hq : 1 ≤ Q)
    (h : M ^ 4 ≤ X * Q ^ 7) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ 4 ∧
      M ^ (24 / 7 : ℝ) * max X (M ^ r) ≤ X * M ^ r * Q ^ (8 - r) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hx₀ := zero_lt_one.trans_le hx
  have hq₀ := zero_lt_one.trans_le hq
  have he : (M ^ (24 / 7 : ℝ)) ^ 7 = M ^ 24 := by
    rw [← Real.rpow_mul_natCast hm₀.le]
    norm_num
  by_cases h₂ : X ≤ M ^ 2
  · refine ⟨2, by decide, by decide, ?_⟩
    rw [max_eq_right h₂, mul_right_comm X]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    rw [he]
    calc
      _ = (M ^ 4) ^ 6 := by ring
      _ ≤ (X * Q ^ 7) ^ 6 := by gcongr
      _ ≤ X * (X * Q ^ 7) ^ 6 := le_mul_of_one_le_left (by positivity) hx
      _ = _ := by ring
  have hx₂ := le_of_not_ge h₂
  by_cases h₃ : X ≤ M ^ 3
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [max_eq_right h₃, mul_right_comm X]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    rw [he]
    calc
      _ = (M ^ 2) ^ 2 * (M ^ 4) ^ 5 := by ring
      _ ≤ X ^ 2 * (X * Q ^ 7) ^ 5 := by gcongr
      _ = _ := by ring
  have hx₃ := le_of_not_ge h₃
  refine ⟨4, by decide, by decide, ?_⟩
  rcases le_total X (M ^ 4) with h₄ | h₄
  · rw [max_eq_right h₄, mul_right_comm X]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    rw [he]
    calc
      _ = M ^ 8 * (M ^ 4) ^ 4 := by ring
      _ ≤ M ^ 9 * (X * Q ^ 7) ^ 4 := by gcongr; norm_num
      _ = (M ^ 3) ^ 3 * (X * Q ^ 7) ^ 4 := by ring
      _ ≤ X ^ 3 * (X * Q ^ 7) ^ 4 := by gcongr
      _ = _ := by ring
  · rw [max_eq_left h₄, mul_comm _ X]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq))
    apply mul_le_mul_of_nonneg_left _ hx₀.le
    exact_mod_cast Real.rpow_le_rpow_of_exponent_le hm (show (24 / 7 : ℝ) ≤ 4 by norm_num)

private lemma remaining_factors {p r : ℕ} (hp : 16 ≤ p) (hr : 2 ≤ r) (hr' : r ≤ 4)
    {W Q K : ℝ} (hw : 0 ≤ W) (hw' : W ≤ 1) (hq : 1 ≤ Q) (hk : 1 ≤ K)
    (h : W ^ 2 * Q ≤ K) :
    W ^ p ≤ K ^ 6 / Q ^ (8 - r) * W ^ (2 * r) := by
  have hq₀ := zero_lt_one.trans_le hq
  have hk₀ := zero_lt_one.trans_le hk
  apply (pow_le_pow_of_le_one hw hw' hp).trans
  rw [show 16 = 2 * (8 - r) + 2 * r by omega, pow_add, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity), ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h _).trans (pow_le_pow_right₀ hk (by omega))

private lemma scale_bound {M X Q K : ℝ} (hm : 1 ≤ M) (hx : M ≤ X)
    (hq : 1 ≤ Q) (hk : 1 ≤ K) {r : ℕ} (hr : r ≤ 4)
    (hrx : M ^ (24 / 7 : ℝ) * max X (M ^ r) ≤ X * M ^ r * Q ^ (8 - r)) :
    M ^ (24 / 7 : ℝ) * (K ^ 6 / Q ^ (8 - r)) *
        (5 * (2 / M) ^ r * (16 * max X (M ^ r)) *
          (1 + log (16 * max X (M ^ r))) ^ (2 ^ (0 * r + 2 * (r - 1)) + 1 : ℕ)) ≤
      1280 * X * K ^ 6 * (1 + log (16 * X ^ 4)) ^ 65 := by
  have hm₀ := zero_lt_one.trans_le hm
  have hx₁ := hm.trans hx
  have hx₀ := hm₀.trans_le hx
  have hq₀ := zero_lt_one.trans_le hq
  have hk₀ := zero_lt_one.trans_le hk
  have hv₁ : 1 ≤ 16 * max X (M ^ r) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_of_le_left hx₁)
  have hv : max X (M ^ r) ≤ X ^ 4 := max_le (le_self_pow₀ hx₁ (by decide))
    ((pow_le_pow_right₀ hm hr).trans (by gcongr))
  have hlog := log_nonneg hv₁
  have hl : 1 ≤ 1 + log (16 * X ^ 4) := le_add_of_nonneg_right
    (log_nonneg (hv₁.trans (by gcongr)))
  have hL : (1 + log (16 * max X (M ^ r))) ^ (2 ^ (0 * r + 2 * (r - 1)) + 1 : ℕ) ≤
      (1 + log (16 * X ^ 4)) ^ 65 := by
    refine le_trans (b := (1 + log (16 * X ^ 4)) ^ (2 ^ (0 * r + 2 * (r - 1)) + 1 : ℕ))
      (by gcongr) (pow_le_pow_right₀ hl ?_)
    interval_cases r <;> decide
  rw [← mul_assoc]
  refine mul_le_mul ?_ hL (by positivity) (by positivity)
  have ha : (2 : ℝ) ^ r ≤ 16 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr).trans
    (by norm_num)
  have hb := mul_le_mul ha hrx (by positivity) (by positivity)
  rw [div_pow]
  field_simp
  linarith only [hb]

/-- **High moments of a normalized Dirichlet polynomial with a cancellation bound.**
Suppose $M$ is an integer, $1≤M≤X$, $0≤U≤X$, $K,Q≥1$, $M^4≤XQ^7$, and $n|c_n|^2≤2/M$ for
$1≤n≤2M$. If $W(t)=|\sum_{n=1}^{2M}c_n n^{-it}|$ satisfies $W≤1$ and $QW^2≤K$ on
$[U/2,U]$, then for all integers $p≥16$, the integral there of $M^{24/7}W^p$ is at
most $1280XK^6(1+\log(16 X^4))^{65}$. -/
public theorem integral_high_moment_le {M p : ℕ} (hm : 1 ≤ M) (hp : 16 ≤ p)
    {U X Q K : ℝ} (hx : M ≤ X) (hu : 0 ≤ U) (hux : U ≤ X)
    (hq : 1 ≤ Q) (hk : 1 ≤ K) (h : (M : ℝ) ^ 4 ≤ X * Q ^ 7)
    {c : ℕ → ℂ} (hc : Controlled (2 * M) 0 (2 / M) c)
    (hw : ∀ t ∈ Set.Icc (U / 2) U, ‖value (2 * M) c t‖ ≤ 1 ∧
      ‖value (2 * M) c t‖ ^ 2 * Q ≤ K) :
    (∫ t in U / 2..U, (M : ℝ) ^ (24 / 7 : ℝ) * ‖value (2 * M) c t‖ ^ p) ≤
      1280 * X * K ^ 6 * (1 + log (16 * X ^ 4)) ^ 65 := by
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  have hx₀ := hm₀.trans_le hx
  have hk₀ := zero_lt_one.trans_le hk
  have hq₀ := zero_lt_one.trans_le hq
  obtain ⟨r, hr, hr', hrx⟩ := select_moment hm' (hm'.trans hx) hq h
  let V := 16 * max X ((M : ℝ) ^ r)
  have hl : ((↑(2 * M) : ℝ)) ^ r ≤ V := by
    push_cast
    rw [mul_pow]
    exact mul_le_mul ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr').trans
      (by norm_num)) (le_max_right _ _) (by positivity) (by norm_num)
  have huv : U ≤ V := hux.trans ((le_max_left _ _).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have he := even_moment_of_length_le (by omega : 1 ≤ 2 * M) (by omega : 1 ≤ r)
    hl hu huv (by positivity) hc
  let A := (M : ℝ) ^ (24 / 7 : ℝ) * (K ^ 6 / Q ^ (8 - r))
  have hv : Continuous (value (2 * M) c) := by unfold value; fun_prop
  calc
    _ ≤ ∫ t in U / 2..U, A * ‖value (2 * M) c t‖ ^ (2 * r) := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t ht
      unfold A
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (remaining_factors hp hr hr' (norm_nonneg _) (hw t ht).1 hq hk (hw t ht).2)
        (by positivity)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left he (by unfold A; positivity)).trans
        (scale_bound hm' hx hq hk hr' hrx)

end MetaMathlibExt.DirichletPolynomial
