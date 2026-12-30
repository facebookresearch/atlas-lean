/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

/-!
# A bounded positivity test for a multiple in an open interval

For integers $g > 0$, $s$ and $t$, whether some multiple of $g$ lies strictly between $s$ and $t$
is decided by finitely many sign conditions: put $L = s^2 + t^2 + 2$ and
$Z(y) = ((y - 1)g - s)(yg - t)$; it is enough to test the integers $y$ with $-L < y \le L$, and
$Z(y) > 0$ outside that range.

## Main results

* `MetaMathlibExt.bounded_positivity_test_interval_multiple`: the bounded test, its product form
  when $t - s \le g$, and the positivity of $Z(y)$ outside the tested range.

## References

* [Yuri Matiyasevich and Julia Robinson, *Two Universal 3-Quantifier Representations of
  Recursively Enumerable Sets*, Teoriya Algorifmov i Matematicheskaya Logika (1974),
  pp. 112–123 (§6, Lemma 3, the product test following (28), and
  (29))][matiyasevich1974two] (not read; unverified)
* The repository page `bounded-positivity-test-for-an-interval-multiple.md` in the folder
  `undecidable-diophantine-problems-over-the-integers` under
  `graph/roadmap/NumberTheory/diophantine-equations` states this lemma.
-/

namespace MetaMathlibExt

/-- Below the tested range, both factors of `((y - 1) * g - s) * (y * g - t)` are negative. -/
private lemma bpt_product_pos_of_le {g s t y : ℤ} (hg : 0 < g)
    (hy : y ≤ -(s ^ 2 + t ^ 2 + 2)) : 0 < ((y - 1) * g - s) * (y * g - t) := by
  have hs : -(s ^ 2 + t ^ 2 + 2) < s := by nlinarith [sq_nonneg (2 * s + 1), sq_nonneg t]
  have ht : -(s ^ 2 + t ^ 2 + 2) < t := by nlinarith [sq_nonneg (2 * t + 1), sq_nonneg s]
  have hy0 : y < 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
  have h1 : (y - 1) * g ≤ y - 1 := by nlinarith
  have h2 : y * g ≤ y := by nlinarith
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- Above the tested range, both factors of `((y - 1) * g - s) * (y * g - t)` are positive. -/
private lemma bpt_product_pos_of_lt {g s t y : ℤ} (hg : 0 < g)
    (hy : s ^ 2 + t ^ 2 + 2 < y) : 0 < ((y - 1) * g - s) * (y * g - t) := by
  have hs : s < s ^ 2 + t ^ 2 + 1 := by nlinarith [sq_nonneg (2 * s - 1), sq_nonneg t]
  have ht : t < s ^ 2 + t ^ 2 + 1 := by nlinarith [sq_nonneg (2 * t - 1), sq_nonneg s]
  have hy0 : 1 < y := by nlinarith [sq_nonneg s, sq_nonneg t]
  have h1 : y - 1 ≤ (y - 1) * g := by nlinarith
  have h2 : y ≤ y * g := by nlinarith
  exact mul_pos (by linarith) (by linarith)

/-- When `t - s ≤ g`, the disjunction tested at `y` holds exactly when the product is positive. -/
private lemma bpt_or_iff_product_pos {g s t y : ℤ} (hst : t - s ≤ g) :
    (s < (y - 1) * g ∨ y * g < t) ↔ 0 < ((y - 1) * g - s) * (y * g - t) := by
  constructor
  · rintro (h | h)
    · exact mul_pos (by linarith) (by nlinarith)
    · exact mul_pos_of_neg_of_neg (by nlinarith) (by linarith)
  · intro h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- **A bounded positivity test for a multiple in an open interval.** Let $g$, $s$ and $t$ be
integers with $g > 0$. Put $L = s^2 + t^2 + 2$ and $Z(y) = ((y - 1)g - s)(yg - t)$ for integers
$y$. Some integer $z$ satisfies $s < zg < t$ if and only if every integer $y$ with $-L < y \le L$
satisfies $(y - 1)g > s$ or $yg < t$. If moreover $t - s \le g$, some integer $z$ satisfies
$s < zg < t$ if and only if $Z(y) > 0$ for every integer $y$ with $-L < y \le L$. Outside the
tested range, $Z(y) > 0$ for every integer $y \le -L$ and every integer $y > L$, without any
condition on $t - s$. The Lean proof is written here.

Source: [Yuri Matiyasevich and Julia Robinson, *Two Universal 3-Quantifier Representations of
Recursively Enumerable Sets*, Teoriya Algorifmov i Matematicheskaya Logika (1974), pp. 112–123
(§6, Lemma 3, the product test following (28), and (29))][matiyasevich1974two] (not read;
unverified). -/
public theorem bounded_positivity_test_interval_multiple (g s t : ℤ) (hg : 0 < g) :
    ((∃ z : ℤ, s < z * g ∧ z * g < t) ↔
        ∀ y : ℤ, -(s ^ 2 + t ^ 2 + 2) < y → y ≤ s ^ 2 + t ^ 2 + 2 →
          s < (y - 1) * g ∨ y * g < t) ∧
      (t - s ≤ g →
        ((∃ z : ℤ, s < z * g ∧ z * g < t) ↔
          ∀ y : ℤ, -(s ^ 2 + t ^ 2 + 2) < y → y ≤ s ^ 2 + t ^ 2 + 2 →
            0 < ((y - 1) * g - s) * (y * g - t))) ∧
      (∀ y : ℤ, y ≤ -(s ^ 2 + t ^ 2 + 2) → 0 < ((y - 1) * g - s) * (y * g - t)) ∧
      ∀ y : ℤ, s ^ 2 + t ^ 2 + 2 < y → 0 < ((y - 1) * g - s) * (y * g - t) := by
  have htest : (∃ z : ℤ, s < z * g ∧ z * g < t) ↔
      ∀ y : ℤ, -(s ^ 2 + t ^ 2 + 2) < y → y ≤ s ^ 2 + t ^ 2 + 2 →
        s < (y - 1) * g ∨ y * g < t := by
    constructor
    · rintro ⟨z, hz1, hz2⟩ y - -
      rcases le_or_gt y z with h | h
      · exact Or.inr (by nlinarith)
      · exact Or.inl (by nlinarith)
    · intro H
      by_contra hne
      push Not at hne
      -- `q * g` is the largest multiple of `g` below `t`, and `(q + 1) * g ≥ t`.
      set q := (t - 1) / g with hq
      have hq1 : q * g ≤ t - 1 := Int.ediv_mul_le _ hg.ne'
      have hq2 : t - 1 < (q + 1) * g := Int.lt_ediv_add_one_mul_self _ hg
      have ht1 : t < s ^ 2 + t ^ 2 + 1 := by nlinarith [sq_nonneg (2 * t - 1), sq_nonneg s]
      have ht2 : -(s ^ 2 + t ^ 2 + 2) < t := by nlinarith [sq_nonneg (2 * t + 1), sq_nonneg s]
      have hhi : q + 1 ≤ s ^ 2 + t ^ 2 + 2 := by
        rcases le_or_gt 0 q with hq0 | hq0
        · have : q ≤ q * g := by nlinarith
          linarith
        · nlinarith [sq_nonneg s, sq_nonneg t]
      have hlo : -(s ^ 2 + t ^ 2 + 2) < q + 1 := by
        rcases le_or_gt (q + 1) 0 with hq0 | hq0
        · have : (q + 1) * g ≤ q + 1 := by nlinarith
          linarith
        · nlinarith [sq_nonneg s, sq_nonneg t]
      rcases H (q + 1) hlo hhi with h | h
      · rw [add_sub_cancel_right] at h
        linarith [hne q h]
      · linarith
  refine ⟨htest, fun hst => htest.trans ?_, fun y hy => bpt_product_pos_of_le hg hy,
    fun y hy => bpt_product_pos_of_lt hg hy⟩
  exact forall_congr' fun y => imp_congr_right fun _ => imp_congr_right fun _ =>
    bpt_or_iff_product_pos hst

end MetaMathlibExt
