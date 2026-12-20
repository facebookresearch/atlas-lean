/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Eventual order of consecutive Hofstadter functions

At a root `α` the growth rate `α ^ (k + j)` equals `(1 - α) * α ^ j`.
Bernoulli's inequality compares these products on either side of `j / (j + 1)`.
-/

open Filter

namespace MetaMathlibExt

/-- **Eventual order of iterates of consecutive Hofstadter functions.** Let $k \ge 1$, let $F_k$ be
the generalized Hofstadter function, write $F_k^i$ for its $i$-fold iterate, let $\alpha > 0$ be
a root of $X^k + X - 1$, and let $\alpha' > 0$ be a root of $X^{k+1} + X - 1$. Then for all
sufficiently large $n$, $F_k(n) < F_{k+1}(n)$, $F_{k+1}^{k+1}(n) < F_k^k(n)$ and
$F_{k+1}^{k+2}(n) < F_k^{k+1}(n)$. Moreover, for every $j \ge 0$: if $j/(j+1) \le \alpha$ or
$j^2 \le k$, then $F_{k+1}^{k+j+1}(n) < F_k^{k+j}(n)$ for all sufficiently large $n$; and if
$\alpha' \le j/(j+1)$ or $k < j$, then $F_k^{k+j}(n) < F_{k+1}^{k+j+1}(n)$ for all sufficiently
large $n$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Corollary 17 (`jis-2026-26.3.3-cor-17`). -/
public theorem hofstadterF_iterate_eventual_order_succ {k : ℕ} (hk : 1 ≤ k) {α α' : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hα' : 0 < α' ∧ α' ^ (k + 1) + α' - 1 = 0) :
    (∀ᶠ n in atTop, hofstadterF k n < hofstadterF (k + 1) n) ∧
      (∀ᶠ n in atTop, (hofstadterF (k + 1))^[k + 1] n < (hofstadterF k)^[k] n) ∧
      (∀ᶠ n in atTop, (hofstadterF (k + 1))^[k + 2] n < (hofstadterF k)^[k + 1] n) ∧
      (∀ j : ℕ, ((j : ℝ) / (j + 1) ≤ α ∨ j ^ 2 ≤ k) →
        ∀ᶠ n in atTop, (hofstadterF (k + 1))^[k + j + 1] n < (hofstadterF k)^[k + j] n) ∧
      (∀ j : ℕ, (α' ≤ (j : ℝ) / (j + 1) ∨ k < j) →
        ∀ᶠ n in atTop, (hofstadterF k)^[k + j] n < (hofstadterF (k + 1))^[k + j + 1] n) := by
  have hk' : 1 ≤ k + 1 := Nat.succ_pos _
  have ha : α ^ k = 1 - α := by linarith [hα.2]
  have hb : α' ^ (k + 1) = 1 - α' := by linarith [hα'.2]
  have ha1 := sub_pos.mp (ha ▸ pow_pos hα.1 k : 0 < 1 - α)
  have hb1 := sub_pos.mp (hb ▸ pow_pos hα'.1 (k + 1) : 0 < 1 - α')
  have hab : α < α' := by
    by_contra! h
    rw [pow_succ] at hb
    linarith [pow_le_pow_left₀ hα'.1.le h k, mul_lt_mul_of_pos_left hb1 (pow_pos hα'.1 k)]
  -- Apply Bernoulli to x/y. Swapping x and y handles the other side of the maximum.
  have compare (j : ℕ) {x y : ℝ} (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y)
      (hs : 0 < (x - y) * (j * (1 - x) - y)) : (1 - y) * y ^ j < (1 - x) * x ^ j := by
    have h := one_add_mul_sub_le_pow (a := x / y) (by linarith [div_pos hx hy]) j
    rw [div_pow] at h
    have hlt : 1 - y < (1 - x) * (1 + j * (x / y - 1)) := by
      field_simp
      linarith only [hs]
    have h' := hlt.trans_le (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx1.le))
    rw [← mul_div_assoc] at h'
    exact (lt_div_iff₀ (pow_pos hy j)).mp h'
  have lower (j : ℕ) (hj : (j : ℝ) / (j + 1) ≤ α ∨ j ^ 2 ≤ k) :
      ∀ᶠ n in atTop, (hofstadterF (k + 1))^[k + j + 1] n < (hofstadterF k)^[k + j] n := by
    have hbound : j * (1 - α) ≤ α := by
      rcases hj with hj | hj
      · linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < j + 1)).mp hj]
      -- Bernoulli at 1/α gives k(1 - α)² ≤ α².
      have hpos := hα.1
      have h := one_add_mul_sub_le_pow (a := 1 / α) (by linarith [one_div_pos.mpr hpos]) k
      rw [div_pow, one_pow, ha] at h
      field_simp at h
      have hsq : (j * (1 - α)) ^ 2 ≤ α ^ 2 := by
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j : ℝ) ^ 2 ≤ k)
          (sq_nonneg _)).trans (by linarith only [h])
      exact le_of_sq_le_sq hsq hpos.le
    apply hofstadterF_iterate_eventually_lt_of_root_pow_lt hk' hk _ _ hα' hα
    rw [Nat.add_right_comm k j 1, pow_add, pow_add α k, ha, hb]
    exact compare j hα.1 ha1 hα'.1
      (mul_pos_of_neg_of_neg (sub_neg.mpr hab) (sub_neg.mpr (hbound.trans_lt hab)))
  refine ⟨?_, lower 0 (.inr (by simp)), lower 1 (.inr (by simpa using hk)), lower, ?_⟩
  · simpa only [Function.iterate_one] using
      hofstadterF_iterate_eventually_lt_of_root_pow_lt hk hk' 1 1 hα hα' (by simpa using hab)
  intro j hj
  have hbound : α' ≤ j * (1 - α') := by
    rcases hj with hj | hj
    · linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < j + 1)).mp hj]
    have h := one_add_mul_sub_le_pow (a := α') (by linarith [hα'.1]) (k + 1)
    rw [hb] at h
    exact le_trans (b := ((k + 1 : ℕ) : ℝ) * (1 - α')) (by linarith only [h])
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (sub_nonneg.mpr hb1.le))
  apply hofstadterF_iterate_eventually_lt_of_root_pow_lt hk hk' _ _ hα hα'
  rw [Nat.add_right_comm k j 1, pow_add, pow_add α' (k + 1), ha, hb]
  exact compare j hα'.1 hb1 hα.1
    (mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans_le hbound)))

end MetaMathlibExt
