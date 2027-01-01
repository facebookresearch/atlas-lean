/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Interval.Basic
public import MathlibExt.Analysis.Numerical.RealIntervalArithmetic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width of a product of real intervals

For nonempty, closed and bounded real intervals `X` and `Y`, the width of the product `X * Y` of
interval arithmetic is at most `|X| * w(Y) + |Y| * w(X)`, where `w` is the width
(`NonemptyInterval.length`) and `|X|` is the larger absolute value of the two endpoints of `X`.

## Main results

* `NonemptyInterval.length_realArithmetic_product_le`
-/

public section

open scoped Pointwise

namespace NonemptyInterval

private theorem abs_sub_le_length {X : NonemptyInterval ℝ} {x x' : ℝ}
    (hx : x ∈ (X : Set ℝ)) (hx' : x' ∈ (X : Set ℝ)) : |x - x'| ≤ X.length :=
  abs_sub_le_of_le_of_le hx.1 hx.2 hx'.1 hx'.2

/-- **Width of a product of intervals.** For a nonempty, closed and bounded real interval
$X = [a, b]$, write $w(X) = b - a$ for its width and $|X| = \max(|a|, |b|)$ for its magnitude. For
two such intervals $X$ and $Y$ (point intervals and intervals containing $0$ included), the product
interval $X \cdot Y = \{xy : x \in X,\ y \in Y\}$ of interval arithmetic satisfies
$w(X \cdot Y) \le |X|\, w(Y) + |Y|\, w(X)$.

Source: H. Ratschek and J. Rokne, *Formulas for the width of interval products*, Reliable
Computing 1(1) (1995), 9–14, Section 1, p. 9 (the width, the modulus and the product) and p. 10
(the estimate, which the paper credits to Moore (1965)). -/
theorem length_realArithmetic_product_le (X Y : NonemptyInterval ℝ) :
    (X.realArithmetic Y).product.length ≤
      max |X.fst| |X.snd| * Y.length + max |Y.fst| |Y.snd| * X.length := by
  set P := (X.realArithmetic Y).product
  have hset : (P : Set ℝ) = (X : Set ℝ) * (Y : Set ℝ) := (X.realArithmetic Y).product_set
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ (X : Set ℝ), ∃ y ∈ (Y : Set ℝ), x * y = P.snd :=
    Set.mem_mul.1 (hset ▸ Set.right_mem_Icc.2 P.fst_le_snd)
  obtain ⟨x', hx', y', hy', hxy'⟩ : ∃ x ∈ (X : Set ℝ), ∃ y ∈ (Y : Set ℝ), x * y = P.fst :=
    Set.mem_mul.1 (hset ▸ Set.left_mem_Icc.2 P.fst_le_snd)
  calc P.length = x * (y - y') + y' * (x - x') := by
        rw [length, ← hxy, ← hxy']
        ring
    _ ≤ |x| * |y - y'| + |y'| * |x - x'| := by
        rw [← abs_mul, ← abs_mul]
        exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ max |X.fst| |X.snd| * Y.length + max |Y.fst| |Y.snd| * X.length := by
        gcongr
        · exact abs_le_max_abs_abs hx.1 hx.2
        · exact abs_sub_le_length hy hy'
        · exact abs_le_max_abs_abs hy'.1 hy'.2
        · exact abs_sub_le_length hx hx'

end NonemptyInterval
