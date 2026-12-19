/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Unbounded signed three-cube representations

Mahler's formula for one and Werebrusow's for two have three coordinates whose absolute values
all grow. Scaling gives the same conclusion for every nonzero cube and twice a nonzero cube.

## References

* A. Choudhry, *Expressing an integer as a sum of cubes of polynomials*, INTEGERS 24 (2024),
  A26, §1, p. 1, first two displays, <https://math.colgate.edu/~integers/y26/y26.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **Mahler's three cubes for one.** For every integer $t$, the three integers
$9t^4$, $3t-9t^4$, and $1-9t^3$ have cubes summing to one.

Source: A. Choudhry, *Expressing an integer as a sum of cubes of polynomials*, §1, p. 1,
second display, <https://math.colgate.edu/~integers/y26/y26.pdf>, attributed there to Mahler. -/
public theorem mahler_three_cubes (t : ℤ) :
    (9 * t ^ 4) ^ 3 + (3 * t - 9 * t ^ 4) ^ 3 + (1 - 9 * t ^ 3) ^ 3 = 1 := by ring

/-- **Werebrusow's three cubes for two.** For every integer $t$, the three integers
$1+6t^3$, $1-6t^3$, and $-6t^2$ have cubes summing to two.

Source: A. Choudhry, *Expressing an integer as a sum of cubes of polynomials*, §1, p. 1,
first display, <https://math.colgate.edu/~integers/y26/y26.pdf>, attributed there to Werebrusow. -/
public theorem werebrusow_three_cubes (t : ℤ) :
    (1 + 6 * t ^ 3) ^ 3 + (1 - 6 * t ^ 3) ^ 3 + (-6 * t ^ 2) ^ 3 = 2 := by ring

/-- **Three large cubes representing a cube or twice a cube.** Given an integer $a\ne0$ and
any threshold $B$, both $a^3$ and $2a^3$ are sums $x^3+y^3+z^3$ in which each of
$|x|,|y|,|z|$ exceeds $B$.

Source: A. Choudhry, *Expressing an integer as a sum of cubes of polynomials*, §1, p. 1, paragraph
following the first two displays, <https://math.colgate.edu/~integers/y26/y26.pdf>; the statement
for $a^3$ and $2a^3$ with all three cubes large is derived here by scaling and growing the
parameter. -/
public theorem exists_three_large_cubes {a n : ℤ} (ha : a ≠ 0) (hn : n = a ^ 3 ∨ n = 2 * a ^ 3)
    (B : ℕ) : ∃ x y z : ℤ, (B : ℤ) < |x| ∧ (B : ℤ) < |y| ∧ (B : ℤ) < |z| ∧
      x ^ 3 + y ^ 3 + z ^ 3 = n := by
  let t : ℤ := (B + 1 : ℕ)
  have ht : (B : ℤ) < t := by dsimp [t]; omega
  have hpow (k : ℕ) (hk : 0 < k) : t ≤ t ^ k := by
    dsimp only [t]; exact_mod_cast Nat.le_self_pow hk.ne' (B + 1)
  have h₂ := hpow 2 (by decide); have h₃ := hpow 3 (by decide); have h₄ := hpow 4 (by decide)
  have scale (u : ℤ) (h : (B : ℤ) < u ∨ (B : ℤ) < -u) : (B : ℤ) < |a * u| := by
    rw [abs_mul]; have hu : (B : ℤ) < |u| := h.elim (fun H ↦ H.trans_le (le_abs_self u))
      (fun H ↦ H.trans_le (neg_le_abs u))
    apply hu.trans_le
    simpa using mul_le_mul_of_nonneg_right (Int.one_le_abs ha) (abs_nonneg u)
  rcases hn with rfl | rfl
  · refine ⟨a * (9 * t ^ 4), a * (3 * t - 9 * t ^ 4), a * (1 - 9 * t ^ 3),
      scale _ (Or.inl (by linarith)),
      scale _ (Or.inr (by linarith)), scale _ (Or.inr (by linarith)), ?_⟩
    linear_combination a ^ 3 * mahler_three_cubes t
  · refine ⟨a * (1 + 6 * t ^ 3), a * (1 - 6 * t ^ 3), a * (-6 * t ^ 2),
      scale _ (Or.inl (by linarith)),
      scale _ (Or.inr (by linarith)), scale _ (Or.inr (by linarith)), ?_⟩
    linear_combination a ^ 3 * werebrusow_three_cubes t

end MathlibExt.NumberTheory
