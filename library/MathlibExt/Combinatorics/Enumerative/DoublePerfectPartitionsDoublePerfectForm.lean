/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectLeeForms

/-!
# Lee's form of double-perfect partitions

This module proves the decomposition of a double-perfect partition of order one into
ones, twos, and a scaled perfect partition associated with an ordered factorization.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Proposition 1 (Lee), display (3) (`integers-2025-A109-prop-1`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Lee's form of double-perfect partitions.** Let $N \ge 4$ and let $\lambda$ be a
double-perfect partition of $N$ of order $1$. Then there are integers $q_1 \ge 2$ and
$q_2 \ge 1$, with $q_2 = 1$ unless $q_1 = 3$, an integer $k \ge 2$ and integers
$q_3, \dots, q_k \ge 1$ such that, with $B = q_1 + 2q_2 - 1$,
$\lambda = (1^{q_1}, 2^{q_2}, B^{q_3}, (B(q_3+1))^{q_4}, \dots,
(B(q_3+1) \cdots (q_{k-1}+1))^{q_k})$ (for $k = 2$ the only parts are $1$ and $2$).

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Proposition 1 (Lee), display (3) (`integers-2025-A109-prop-1`). -/
public theorem doublePerfect_form (N : ℕ) (hN : 4 ≤ N) (l : Multiset ℕ)
    (hl : IsDoublePerfectOfOrder 1 N l) :
    ∃ q₁ q₂ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ 1 ≤ q₂ ∧ (∀ q ∈ qs, 1 ≤ q) ∧ (q₁ ≠ 3 → q₂ = 1) ∧
      l = Multiset.replicate q₁ 1 + Multiset.replicate q₂ 2 +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 2 * q₂ - 1) * ·) := by
  rcases doublePerfect_lee_forms N hN l hl with ⟨q₂, qs, h₂, hqs, he⟩ | ⟨q₁, qs, h₁, hqs, he⟩
  · refine ⟨3, q₂, qs, by decide, h₂.le, hqs, by simp, ?_⟩
    rwa [show 3 + 2 * q₂ - 1 = 2 * (q₂ + 1) by omega]
  · refine ⟨q₁, 1, qs, h₁, le_rfl, hqs, fun _ => rfl, ?_⟩
    rwa [Multiset.replicate_one, show q₁ + 2 * 1 - 1 = q₁ + 1 by omega]

end

end MetaMathlibExt
