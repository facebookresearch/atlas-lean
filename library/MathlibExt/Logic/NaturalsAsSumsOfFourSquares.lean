/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.NumberTheory.SumFourSquares

/-!
# The natural numbers as the sums of four squares of integers

The natural numbers, read as integers, are exactly the integers that are sums of four squares of
integers. This is the step by which the undecidability of the theory of the natural numbers passes
to the ring of integers: it defines the natural numbers in the ring of integers.

## Main results

* `MathlibExt.Logic.NaturalsAsSumsOfFourSquares.range_natCast_eq_sum_four_sq`: the natural
  numbers are exactly the sums of four squares of integers.

## Implementation notes

The proof combines Lagrange's four-square theorem (`Nat.sum_four_squares`) with the nonnegativity of
sums of squares in an ordered ring (`IsSumSq.nonneg`).
-/

@[expose] public section

namespace MathlibExt.Logic.NaturalsAsSumsOfFourSquares

/-- **The natural numbers are exactly the sums of four squares of integers.** An integer $n$ is a
natural number, that is, $n$ lies in the image of $\mathbb{N} = \{0, 1, 2, \dots\}$ in $\mathbb{Z}$,
if and only if there are integers $a$, $b$, $c$ and $d$ with $n = a^2 + b^2 + c^2 + d^2$:

$$\mathbb{N} = \{a^2 + b^2 + c^2 + d^2 : a, b, c, d \in \mathbb{Z}\},$$

where $\mathbb{N}$ is read as a subset of $\mathbb{Z}$. This is Lagrange's four-square theorem
`Nat.sum_four_squares`, read in $\mathbb{Z}$, together with `IsSumSq.nonneg` for the converse.

Source: J. Koenigsmann, *Undecidability in number theory*, arXiv:1309.0441v1,
<https://arxiv.org/abs/1309.0441v1> (published in Lecture Notes in Mathematics 2111, Springer,
2014, pp. 159–195): the proof of Corollary 1.3, Section 1.3, p. 9 (not read; unverified). -/
theorem range_natCast_eq_sum_four_sq :
    Set.range ((↑) : ℕ → ℤ) = {n : ℤ | ∃ a b c d : ℤ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2} := by
  refine Set.ext fun n => ⟨?_, fun h => ?_⟩
  · -- A natural number is a sum of four squares of natural numbers, by Lagrange's theorem.
    rintro ⟨m, rfl⟩
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares m
    exact ⟨a, b, c, d, by rw [← h]; push_cast; ring⟩
  · -- A sum of squares in an ordered ring is nonnegative.
    obtain ⟨a, b, c, d, rfl⟩ := h
    have hs : IsSumSq (a * a + (b * b + (c * c + (d * d + 0)))) :=
      .sq_add a (.sq_add b (.sq_add c (.sq_add d .zero)))
    have he : a * a + (b * b + (c * c + (d * d + 0))) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by ring
    exact ⟨(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2).toNat, Int.toNat_of_nonneg (he ▸ hs.nonneg)⟩

end MathlibExt.Logic.NaturalsAsSumsOfFourSquares
