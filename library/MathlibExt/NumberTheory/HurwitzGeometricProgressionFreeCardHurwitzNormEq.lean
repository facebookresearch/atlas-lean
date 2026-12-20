/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SumSquares.JacobiFourSquares

/-!
# Counting Hurwitz quaternions of a positive norm

The norm-doubling bijection identifies the fiber of norm $n$ with four-square representations
of $2n$. The even-argument four-square formula then gives the odd-divisor sum.

## References

* M. Asada et al., [*Avoiding 3-Term Geometric Progressions in Hurwitz Quaternions*](https://arxiv.org/pdf/1807.07605),
  §2, Lemma 1, p. 4.
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- The Hurwitz order: quaternions with all coordinates in `ℤ` or all in `ℤ + 1/2`. -/
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)

/-- **Number of Hurwitz quaternions of a given norm.** A Hurwitz quaternion is a quaternion
$q = x_0 + x_1 i + x_2 j + x_3 k$ whose rational coordinates $x_0, x_1, x_2, x_3$ are either all
integers or all halves of odd integers, and its norm is
$\mathrm{Nm}(q) = x_0^2 + x_1^2 + x_2^2 + x_3^2$. For every positive integer $N$, the number of
Hurwitz quaternions of norm $N$ is $24 \sum_{d \mid N,\ d \text{ odd}} d$, that is, $24$ times
the sum of the odd divisors of $N$.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Lemma 1. -/
public theorem card_hurwitz_norm_eq (N : ℕ) (hN : 0 < N) :
    (Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ Quaternion.normSq q = (N : ℚ)).ncard =
      24 * ∑ d ∈ N.divisors with Odd d, d := by
  rw [SumSquares.card_hurwitz_norm_eq_representationNumber_four_double,
    SumSquares.representationNumber_four_double N hN]

end MetaMathlibExt
