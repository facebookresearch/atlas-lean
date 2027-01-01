/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutations
import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsDistribution
import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsRecurrence

/-!
# The total number of fixed points at a given cycle count

For $k \ge 1$, the permutations of an $n$-element set with exactly $k$ cycles (fixed points
counted as cycles of length one) have $n \, c(n - 1, k - 1)$ fixed points in total, read as $0$
when $n = 0$, where $c$ is the unsigned Stirling number of the first kind:
`MetaMathlibExt.sum_mul_kPermFixedPointCount`.
-/

namespace MetaMathlibExt

/-- **Total number of fixed points of permutations with a given number of cycles.** For natural
numbers $n$, $k$ and $j$, let $a(n, k, j)$ be the number of permutations of an $n$-element set
with exactly $k$ cycles (fixed points counted as cycles of length one) and exactly $j$ fixed
points, and let $c(n, k)$ be the unsigned Stirling number of the first kind. Then for every
natural number $n$ and every $k \ge 1$,

$$\sum_{j=0}^{k} j \, a(n, k, j) = n \, c(n - 1, k - 1),$$

where the right-hand side is read as $0$ when $n = 0$.

Dividing by $c(n, k)$, the number of permutations of an $n$-element set with $k$ cycles, gives the
mean $\mu_{n,k} = n \, c(n - 1, k - 1) / c(n, k)$ of the number of fixed points of a uniformly
random such permutation when $n \ge k$.

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Proposition 4 (`integers-2024-A54-prop-4`). -/
public theorem sum_mul_kPermFixedPointCount {n k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1), j * kPermFixedPointCount n k j =
      n * Nat.stirlingFirst (n - 1) (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ', Nat.add_sub_cancel, ← sum_kPermFixedPointCount, Finset.mul_sum]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_kPermFixedPointCount (Nat.le_add_left 1 j)
    (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))]
  simp

end MetaMathlibExt
