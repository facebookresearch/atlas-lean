/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Sum

/-!
# Nonarchimedean absolute values and natural-number casts

This module ports ATLAS `NumberTheoryI` Lemma 1.4 (Section 1.2,
`v1/Atlas/NumberTheoryI/targets.yaml`), in a more general setting: an absolute
value on a commutative semiring is nonarchimedean if and only if every
natural-number cast has absolute value at most `1`. The book states the lemma
for fields, which is the special case where the commutative semiring is a field.
The backward direction is proved with the binomial theorem: if `v n ≤ 1` for
every `n : ℕ`, then `v (x + y) ^ n ≤ (n + 1) * max (v x) (v y) ^ n` for every
`n`, which forces `v (x + y) ≤ max (v x) (v y)`.

The companion statements of Corollary 1.5 are already in MathlibExt, in
`MathlibExt/Analysis/AbsoluteValue/FiniteField.lean`
(`AbsoluteValue.isNonarchimedean_of_charP` and
`AbsoluteValue.eq_one_of_ne_zero_of_finite`), so they are not repeated here.
-/

@[expose] public section

namespace AbsoluteValue

variable {K : Type*} [CommSemiring K]

/-- If `a ^ n ≤ (n + 1) * b ^ n` for every natural number `n` and `0 ≤ b`, then `a ≤ b`. -/
private theorem le_of_pow_le_succ_mul_pow {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a ^ n ≤ (n + 1) * b ^ n) : a ≤ b := by
  by_contra hlt
  rw [not_le] at hlt
  rcases hb.eq_or_lt with rfl | hb'
  · have := h 1
    simp at this
    linarith
  · have hrn : ∀ n : ℕ, (a / b) ^ n ≤ n + 1 := by
      intro n
      rw [div_pow, div_le_iff₀ (pow_pos hb' n)]
      exact h n
    set d := a / b - 1 with hd
    have hd0 : 0 < d := by
      have hr1 : 1 < a / b := by rw [one_lt_div hb']; exact hlt
      rw [hd]; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / d ^ 2)
    have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm' : 2 < (m : ℝ) * d ^ 2 := by rwa [div_lt_iff₀ (by positivity)] at hm
    have h1 : 1 + (m : ℝ) * d ≤ (a / b) ^ m := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ d by linarith) m
      simpa [hd] using this
    have h2 := hrn (2 * m)
    rw [pow_mul'] at h2
    have h3 : (1 + (m : ℝ) * d) ^ 2 ≤ ((a / b) ^ m) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    push_cast at h2
    have h4 : (m : ℝ) * 2 < (m : ℝ) * ((m : ℝ) * d ^ 2) := mul_lt_mul_of_pos_left hm' hm0
    nlinarith

/-- **Nonarchimedean criterion for absolute values.** Let $K$ be a commutative semiring (for
example a field) and $v$ a real-valued absolute value on $K$. Then $v$ is nonarchimedean, that is,
$v(x + y) \le \max(v(x), v(y))$ for all $x, y \in K$, if and only if $v(n) \le 1$ for every
natural number $n$, viewed as the element $n \cdot 1$ of $K$.

Source: ATLAS NumberTheoryI, Section 1.2, Lemma 1.4, which is the special case where $K$ is a
field. -/
public theorem isNonarchimedean_iff_natCast_le_one (v : AbsoluteValue K ℝ) :
    IsNonarchimedean v ↔ ∀ n : ℕ, v (n : K) ≤ 1 := by
  constructor
  · intro h
    have h1 : v (1 : K) ≤ 1 := by
      rcases subsingleton_or_nontrivial K with hK | hK
      · rw [Subsingleton.elim (1 : K) 0, v.map_zero]; exact zero_le_one
      · rw [v.map_one]
    intro n
    induction n with
    | zero => simp
    | succ n ih => push_cast; exact (h _ _).trans (max_le ih h1)
  · intro hv
    rcases subsingleton_or_nontrivial K with hK | hK
    · intro x y
      have hz : ∀ z : K, v z = 0 := fun z => by rw [Subsingleton.elim z 0, v.map_zero]
      simp [hz]
    intro x y
    have hM0 : 0 ≤ max (v x) (v y) := le_max_of_le_left (v.nonneg x)
    apply le_of_pow_le_succ_mul_pow hM0
    intro n
    rw [← v.map_pow, add_pow]
    calc v (∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : K))
        ≤ ∑ k ∈ Finset.range (n + 1), v (x ^ k * y ^ (n - k) * (n.choose k : K)) :=
          v.sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (max (v x) (v y)) ^ n := by
          apply Finset.sum_le_sum
          intro k hk
          rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow]
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have e : max (v x) (v y) ^ n =
              max (v x) (v y) ^ k * max (v x) (v y) ^ (n - k) := by
            rw [← pow_add, Nat.add_sub_cancel' hkn]
          rw [e]
          calc v x ^ k * v y ^ (n - k) * v (n.choose k : K)
              ≤ v x ^ k * v y ^ (n - k) * 1 :=
                mul_le_mul_of_nonneg_left (hv _)
                  (mul_nonneg (pow_nonneg (v.nonneg _) _) (pow_nonneg (v.nonneg _) _))
            _ = v x ^ k * v y ^ (n - k) := mul_one _
            _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _)
                (pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) _)
                (pow_nonneg (v.nonneg _) _) (pow_nonneg hM0 _)
      _ = (n + 1) * max (v x) (v y) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring

/-- **Absolute values bounded by one on the natural numbers are nonarchimedean.**
Let $K$ be a commutative semiring (for example a field) and $v$ a real-valued absolute value on
$K$. If $v(n) \le 1$ for every natural number $n$, viewed as the element $n \cdot 1$ of $K$, then
$v$ is nonarchimedean: $v(x + y) \le \max(v(x), v(y))$ for all $x, y \in K$.

Source: ATLAS NumberTheoryI, Section 1.2, backward direction of Lemma 1.4, which is the special
case where $K$ is a field. -/
public theorem isNonarchimedean_of_natCast_le_one (v : AbsoluteValue K ℝ)
    (hv : ∀ n : ℕ, v (n : K) ≤ 1) : IsNonarchimedean v :=
  (v.isNonarchimedean_iff_natCast_le_one).mpr hv

/-- **Nonarchimedean criterion using positive integers.** Let $K$ be a commutative semiring (for
example a field) and $v$ a real-valued absolute value on $K$. Then $v$ is nonarchimedean, that is,
$v(x + y) \le \max(v(x), v(y))$ for all $x, y \in K$, if and only if $v(n) \le 1$ for every
positive integer $n$, viewed as the element $n \cdot 1$ of $K$.

The case $n = 0$ may be omitted because $v(0) = 0 \le 1$.

Source: ATLAS NumberTheoryI, Section 1.2, Lemma 1.4 (in the book's form), which is the special
case where $K$ is a field. -/
public theorem isNonarchimedean_iff_natCast_le_one_of_pos
    (v : AbsoluteValue K ℝ) :
    IsNonarchimedean v ↔ ∀ n : ℕ, 0 < n → v (n : K) ≤ 1 := by
  rw [v.isNonarchimedean_iff_natCast_le_one]
  constructor
  · intro h n _
    exact h n
  · intro h n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [v.map_zero]
    · exact h n hn

end AbsoluteValue

end
