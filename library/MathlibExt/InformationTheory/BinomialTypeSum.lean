/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import MathlibExt.InformationTheory.BinaryTypeStirlingBounds

/-!
# The sum of the binomial maximum-likelihood terms

For $m \ge 8$ (`sum_choose_mul_div_pow_le_two_mul_sqrt`),

$$
\sum_{k=0}^{m} \binom{m}{k} \Big(\frac{k}{m}\Big)^k \Big(1 - \frac{k}{m}\Big)^{m - k}
\le 2\sqrt{m}.
$$

The $k$-th term is the probability that a binomial variable with $m$ trials and success
probability $k/m$ takes the value $k$. The upper bound
$\binom{m}{k} \le e^{m h(k/m)}/\sqrt{2\pi k(m - k)/m}$ on the type class, with $h$ the binary
entropy (`InformationTheory.binary_type_stirling_bounds`), bounds the terms with $0 < k < m$ by
$\sqrt{m/(2\pi)}/\sqrt{k(m - k)}$, since $(k/m)^k (1 - k/m)^{m - k} = e^{-m h(k/m)}$. The
function $x \mapsto 1/\sqrt{x(m - x)}$ is the derivative of $F(x) = \arcsin((2x - m)/m)$ on
$(0, m)$; it decreases on $(0, m/2]$ and increases on $[m/2, m)$, so the mean value theorem bounds
its values at the integers by increments of $F$ over disjoint intervals, and the sum by
$F(m) - F(0) = \pi$. The two extreme terms are $1$, and
$2 + \sqrt{\pi m/2} \le 2\sqrt{m}$ for $m \ge 8$.

## References

* A. Maurer, *A note on the PAC Bayesian theorem*, arXiv:cs/0411099 (2004).
-/

public section

open Real Finset

namespace MathlibExt.InformationTheory

/-! ### One term -/

-- A term with `0 < k < m` is at most `√(m / (2π)) / √(k (m - k))`.
private theorem term_le {m k : ℕ} (hk : 0 < k) (hkm : k < m) :
    (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (1 - (k : ℝ) / m) ^ (m - k) ≤
      √(m / (2 * π)) * (1 / √(k * (m - k))) := by
  have hj : 0 < m - k := by omega
  have hn : k + (m - k) = m := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hjR : ((m - k : ℕ) : ℝ) = m - k := Nat.cast_sub hkm.le
  have hmk : (0 : ℝ) < m - k := by rw [← hjR]; exact_mod_cast hj
  obtain ⟨-, hB⟩ := InformationTheory.binary_type_stirling_bounds k (m - k) hk hj
  simp only [hn] at hB
  set p := (k : ℝ) / m with hp
  have hp0 : 0 < p := div_pos hkR hmR
  have hq0 : 0 < 1 - p := by rw [hp, sub_pos, div_lt_one hmR]; exact_mod_cast hkm
  -- The product of the powers is `exp (-m h(p))`.
  have hpow : p ^ k * (1 - p) ^ (m - k) * exp (m * binEntropy p) = 1 := by
    have hmp : (m : ℝ) * p = k := by rw [hp]; field_simp
    have hmq : (m : ℝ) * (1 - p) = ((m - k : ℕ) : ℝ) := by rw [hjR, hp]; field_simp
    have hh : (m : ℝ) * binEntropy p = k * log p⁻¹ + ((m - k : ℕ) : ℝ) * log (1 - p)⁻¹ := by
      rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, log_inv, log_inv,
        ← hmp, ← hmq]
      ring
    rw [hh, exp_add, exp_nat_mul, exp_nat_mul, exp_log (inv_pos.2 hp0), exp_log (inv_pos.2 hq0)]
    rw [show p ^ k * (1 - p) ^ (m - k) * (p⁻¹ ^ k * (1 - p)⁻¹ ^ (m - k)) =
      (p ^ k * p⁻¹ ^ k) * ((1 - p) ^ (m - k) * (1 - p)⁻¹ ^ (m - k)) by ring, ← mul_pow,
      ← mul_pow, mul_inv_cancel₀ hp0.ne', mul_inv_cancel₀ hq0.ne', one_pow, one_pow, mul_one]
  have hv : (m : ℝ) * p * (1 - p) = k * (m - k) / m := by rw [hp]; field_simp
  rw [hv] at hB
  have hpos : 0 < p ^ k * (1 - p) ^ (m - k) := by positivity
  calc (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) =
        (m.choose k : ℝ) * (p ^ k * (1 - p) ^ (m - k)) := by ring
    _ ≤ exp (m * binEntropy p) / √(2 * π * (k * (m - k) / m)) * (p ^ k * (1 - p) ^ (m - k)) :=
        mul_le_mul_of_nonneg_right hB hpos.le
    _ = 1 / √(2 * π * (k * (m - k) / m)) := by
        rw [div_mul_eq_mul_div, mul_comm (exp _), hpow]
    _ = √(m / (2 * π)) * (1 / √(k * (m - k))) := by
        rw [show 2 * π * (k * (m - k) / m) = (k * (m - k)) / (m / (2 * π)) by
          field_simp, sqrt_div' _ (by positivity : (0 : ℝ) ≤ m / (2 * π))]
        have h1 : 0 < √((k : ℝ) * (m - k)) := sqrt_pos.2 (mul_pos hkR hmk)
        have h2 : 0 < √((m : ℝ) / (2 * π)) := sqrt_pos.2 (by positivity)
        field_simp

/-! ### The sum of the reciprocal square roots -/

-- `x ↦ arcsin ((2x - m)/m)` has derivative `1 / √(x (m - x))` on `(0, m)`.
private theorem hasDerivAt_arcsin_rate {m x : ℝ} (hx0 : 0 < x) (hxm : x < m) :
    HasDerivAt (fun y ↦ arcsin ((2 * y - m) / m)) (1 / √(x * (m - x))) x := by
  have hm : 0 < m := by linarith
  have hu1 : (2 * x - m) / m ≠ -1 := by
    rw [ne_eq, div_eq_iff hm.ne']
    intro h
    linarith
  have hu2 : (2 * x - m) / m ≠ 1 := by
    rw [ne_eq, div_eq_iff hm.ne']
    intro h
    linarith
  have hin : HasDerivAt (fun y ↦ (2 * y - m) / m) (2 / m) x := by
    have h := (((hasDerivAt_id' x).const_mul 2).sub_const m).div_const m
    exact h.congr_deriv (by ring)
  have h := (hasDerivAt_arcsin hu1 hu2).comp x hin
  refine h.congr_deriv ?_
  have hpos : 0 < x * (m - x) := mul_pos hx0 (by linarith)
  have h1 : 1 - ((2 * x - m) / m) ^ 2 = (2 * √(x * (m - x)) / m) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, sq_sqrt hpos.le]
    field_simp
    ring
  rw [h1, sqrt_sq (by positivity)]
  have hs : 0 < √(x * (m - x)) := sqrt_pos.2 hpos
  field_simp

-- The mean value theorem for `arcsin ((2x - m)/m)` against a lower bound of its derivative.
private theorem mul_le_arcsin_sub {m a b v : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ m)
    (hv : ∀ x ∈ Set.Ioo a b, v ≤ 1 / √(x * (m - x))) :
    (b - a) * v ≤ arcsin ((2 * b - m) / m) - arcsin ((2 * a - m) / m) := by
  have hmono : MonotoneOn (fun x ↦ arcsin ((2 * x - m) / m) - x * v) (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (f' := fun x ↦ 1 / √(x * (m - x)) - v) ?_ ?_ ?_
    · exact (continuous_arcsin.comp (by fun_prop)).continuousOn.sub
        (continuous_id.mul continuous_const).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have h := (hasDerivAt_arcsin_rate (by linarith [hx.1]) (by linarith [hx.2])).sub
        ((hasDerivAt_id' x).mul_const v)
      exact (h.congr_deriv (by ring)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact sub_nonneg.2 (hv x hx)
  have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this
  linarith

-- The sum of `1 / √(k (m - k))` over `0 < k < m` is at most `π`.
private theorem sum_inv_sqrt_le_pi {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ Ico 1 m, 1 / √((k : ℝ) * (m - k)) ≤ π := by
  set F : ℕ → ℝ := fun n ↦ arcsin ((2 * (n : ℝ) - m) / m) with hF
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set r := m / 2 with hr
  have hr2 : 2 * r ≤ m := Nat.mul_div_le m 2
  have hr2' : m < 2 * r + 2 := by omega
  -- Below `m / 2`, the function decreases: compare with the interval `[k - 1, k]`.
  have hlow : ∀ k ∈ Ico 1 (r + 1), 1 / √((k : ℝ) * (m - k)) ≤ F k - F (k - 1) := by
    intro k hk
    rw [mem_Ico] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have h2k : 2 * (k : ℝ) ≤ m := by exact_mod_cast (show 2 * k ≤ m by omega)
    have hcast : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk.1, Nat.cast_one]
    have h := mul_le_arcsin_sub (m := m) (a := k - 1) (b := k) (v := 1 / √((k : ℝ) * (m - k)))
      (by linarith) (by linarith) (by linarith) fun x hx ↦ by
        have hx0 : 0 < x * (m - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
        refine one_div_le_one_div_of_le (sqrt_pos.2 hx0) (sqrt_le_sqrt ?_)
        nlinarith [hx.1, hx.2]
    simp only [hF, hcast]
    linarith
  -- Above `m / 2`, the function increases: compare with the interval `[k, k + 1]`.
  have hhigh : ∀ k ∈ Ico (r + 1) m, 1 / √((k : ℝ) * (m - k)) ≤ F (k + 1) - F k := by
    intro k hk
    rw [mem_Ico] at hk
    have hk1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast (show k + 1 ≤ m by omega)
    have h2k : (m : ℝ) < 2 * k := by exact_mod_cast (show m < 2 * k by omega)
    have h := mul_le_arcsin_sub (m := m) (a := k) (b := k + 1) (v := 1 / √((k : ℝ) * (m - k)))
      (by positivity) (by linarith) hk1 fun x hx ↦ by
        have hx0 : 0 < x * (m - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
        refine one_div_le_one_div_of_le (sqrt_pos.2 hx0) (sqrt_le_sqrt ?_)
        nlinarith [hx.1, hx.2]
    simp only [hF]
    push_cast
    linarith
  have hmid : F r ≤ F (r + 1) := by
    have h := mul_le_arcsin_sub (m := m) (a := r) (b := r + 1) (v := 0) (by positivity)
      (by linarith) (by exact_mod_cast (show r + 1 ≤ m by omega)) fun x hx ↦ by positivity
    simp only [hF]
    push_cast
    linarith
  rw [← sum_Ico_consecutive _ (show 1 ≤ r + 1 by omega) (show r + 1 ≤ m by omega)]
  have h1 := sum_le_sum hlow
  have h2 := sum_le_sum hhigh
  have t1 : ∑ k ∈ Ico 1 (r + 1), (F k - F (k - 1)) = F r - F 0 := by
    rw [sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, add_tsub_cancel_left]
    rw [show ∑ l ∈ range r, (F (1 + l) - F l) = ∑ l ∈ range r, (F (l + 1) - F l) from
      sum_congr rfl fun l _ ↦ by rw [add_comm], sum_range_sub]
  have t2 : ∑ k ∈ Ico (r + 1) m, (F (k + 1) - F k) = F m - F (r + 1) :=
    sum_Ico_sub F (show r + 1 ≤ m by omega)
  have hF0 : F 0 = -(π / 2) := by
    simp only [hF, Nat.cast_zero, mul_zero, zero_sub, neg_div, div_self hmR.ne', arcsin_neg,
      arcsin_one]
  have hFm : F m = π / 2 := by
    simp only [hF]
    rw [show (2 * (m : ℝ) - m) / m = 1 by field_simp; ring, arcsin_one]
  linarith

/-! ### The sum -/

/-- **For every integer $m \ge 8$,
$\sum_{k=0}^{m} \binom{m}{k} (k/m)^k (1 - k/m)^{m - k} \le 2\sqrt{m}$.** The $k$-th term is the
probability that a binomial variable with $m$ trials and success probability $k/m$ takes the
value $k$, with $0^0 = 1$.

Source: in substance, A. Maurer, *A note on the PAC Bayesian theorem*, arXiv:cs/0411099 (2004). -/
theorem sum_choose_mul_div_pow_le_two_mul_sqrt {m : ℕ} (hm : 8 ≤ m) :
    ∑ k ∈ range (m + 1), (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (1 - (k : ℝ) / m) ^ (m - k) ≤
      2 * √m := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot hm0]
  simp only [Nat.choose_zero_right, Nat.cast_zero, zero_div, pow_zero, Nat.cast_one,
    sub_zero, one_pow, Nat.choose_self, div_self hmR.ne', sub_self, mul_one, Nat.sub_self]
  have hmid : ∑ k ∈ Ico (0 + 1) m,
      (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (1 - (k : ℝ) / m) ^ (m - k) ≤
      √(m / (2 * π)) * π := by
    calc ∑ k ∈ Ico (0 + 1) m,
          (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (1 - (k : ℝ) / m) ^ (m - k)
        ≤ ∑ k ∈ Ico 1 m, √(m / (2 * π)) * (1 / √((k : ℝ) * (m - k))) :=
          sum_le_sum fun k hk ↦ by
            rw [mem_Ico] at hk
            exact term_le (by omega) hk.2
      _ = √(m / (2 * π)) * ∑ k ∈ Ico 1 m, 1 / √((k : ℝ) * (m - k)) := by rw [mul_sum]
      _ ≤ √(m / (2 * π)) * π :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_pi hm0) (sqrt_nonneg _)
  -- `2 + √(π m / 2) ≤ 2 √m` for `m ≥ 8`.
  set s := √(m : ℝ) with hs
  have hs2 : s ^ 2 = m := sq_sqrt hmR.le
  have hm8 : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hs28 : (2.8 : ℝ) ≤ s := by
    rw [hs, show (2.8 : ℝ) = √(2.8 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by norm_num; linarith)
  set q := √(m / (2 * π)) * π with hq
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ^ 2 = π / 2 * s ^ 2 := by
    rw [hq, mul_pow, sq_sqrt (by positivity), hs2]
    field_simp
  have hpi := pi_lt_d2
  have hqle : q ≤ 2 * s - 2 := by
    have hsq : q ^ 2 ≤ (2 * s - 2) ^ 2 := by
      rw [hq2]
      nlinarith [mul_le_mul_of_nonneg_left hs28 (by norm_num : (0 : ℝ) ≤ 2.425)]
    nlinarith
  linarith

end MathlibExt.InformationTheory
