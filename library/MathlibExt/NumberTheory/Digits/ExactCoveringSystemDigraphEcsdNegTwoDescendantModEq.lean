/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Descendants of `G(-2n + a₁, -2n + a₂)` modulo `|a₁ - a₂|`

For all integers `a₁`, `a₂`, `m`, `n` and every `k : ℕ`, if `n` is a `k`-descendant of `m` in the
digraph `G(-2n + a₁, -2n + a₂)`, then `n ≡ (-2) ^ k * m + a₁ * ((1 - (-2) ^ k) / 3)` modulo
`|a₁ - a₂|`.

## Main results

* `MetaMathlibExt.ecsd_neg_two_descendant_modEq`: the congruence for every `k`-descendant.
-/

namespace MetaMathlibExt

/-- **Descendants modulo the difference of offsets.** Let $a_1, a_2, x, y$ be integers and
$k \in \mathbb{N}$. If $y$ is a $k$-descendant of $x$ in $G(-2n + a_1, -2n + a_2)$, that is,
the end of a directed walk of exactly $k$ edges from $x$, then

$$y \equiv (-2)^k x + a_1 \cdot \frac{1 - (-2)^k}{3} \pmod{|a_1 - a_2|}.$$

The quotient is an integer because $3$ divides $1 - (-2)^k$.

The exact-covering condition on $a_1, a_2$ is not needed.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 8
(`integers-2026-A107-thm-8`). -/
public theorem ecsd_neg_two_descendant_modEq (a₁ a₂ m n : ℤ) (k : ℕ)
    (h : IsKDescendant (ecsdAdj ![-2, -2] ![a₁, a₂]) k m n) :
    n ≡ (-2) ^ k * m + a₁ * ((1 - (-2) ^ k) / 3) [ZMOD |a₁ - a₂|] := by
  -- the two offsets agree modulo `|a₁ - a₂|`, so both edges act as `x ↦ -2 * x + a₁`
  have ha : a₂ ≡ a₁ [ZMOD |a₁ - a₂|] := Int.modEq_iff_dvd.mpr (abs_dvd_self _)
  induction k generalizing n with
  | zero =>
    rw [isKDescendant_zero] at h
    subst h
    simp
  | succ k ih =>
    obtain ⟨x, hx, hxn⟩ := h
    rw [ecsdAdj_two] at hxn
    have hn : n ≡ -2 * x + a₁ [ZMOD |a₁ - a₂|] := by
      rcases hxn with rfl | rfl
      · rfl
      · exact Int.ModEq.add_left _ ha
    -- `3 ∣ 1 - (-2) ^ k`, since `-2 ≡ 1` modulo `3`
    obtain ⟨c, hc⟩ : (3 : ℤ) ∣ 1 - (-2) ^ k := by
      have h3 : (-2 : ℤ) ^ k ≡ 1 ^ k [ZMOD 3] := Int.ModEq.pow k (by decide)
      rw [one_pow] at h3
      exact h3.dvd
    have hq : (1 - (-2 : ℤ) ^ (k + 1)) / 3 = 1 - 2 * c := by
      rw [show (1 - (-2 : ℤ) ^ (k + 1)) = 3 * (1 - 2 * c) by
        rw [pow_succ]; linear_combination (-2 : ℤ) * hc]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    have hx' := ih x hx
    rw [hc, Int.mul_ediv_cancel_left _ (by norm_num)] at hx'
    rw [hq]
    calc n ≡ -2 * x + a₁ [ZMOD |a₁ - a₂|] := hn
      _ ≡ -2 * ((-2) ^ k * m + a₁ * c) + a₁ [ZMOD |a₁ - a₂|] := (hx'.mul_left (-2)).add_right a₁
      _ = (-2) ^ (k + 1) * m + a₁ * (1 - 2 * c) := by ring

end MetaMathlibExt
