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
  obtain ⟨β, hβ, hcases⟩ := (isDoublePerfect_one_iff N hN l).mp hl
  obtain ⟨as, has, -, rfl⟩ := exists_factorization_of_perfect _ β hβ
  obtain ⟨qs, hqs, rfl⟩ : ∃ qs : List ℕ, (∀ q ∈ qs, 1 ≤ q) ∧ as = qs.map (· + 1) :=
    ⟨as.map (· - 1), List.forall_mem_map.mpr fun a ha => Nat.le_sub_of_add_le (has a ha), by
      rw [List.map_map]
      exact ((List.map_congr_left fun a ha =>
        Nat.sub_add_cancel (one_le_two.trans (has a ha))).trans (List.map_id as)).symm⟩
  have hs := hβ.2.1
  rcases qs with _ | ⟨q, qs⟩ <;> simp only [List.map, perfectPartitionOfFactorization] at hs hcases
  · simp at hs; omega
  obtain rfl | hq := (hqs q (by simp)).eq_or_lt
  · rcases qs with _ | ⟨t, qs⟩
    · simp [perfectPartitionOfFactorization] at hs; omega
    have ht := hqs t (by simp)
    obtain ⟨-, rfl⟩ | ⟨h, -⟩ := hcases
    · refine ⟨3, t, qs, by decide, ht, fun q hq => hqs q (by simp [hq]), by simp, ?_⟩
      rw [show 3 + 2 * t - 1 = 2 * (t + 1) by omega]
      simp [perfectPartitionOfFactorization, Multiset.replicate_succ, ← Multiset.singleton_add,
        mul_assoc, add_assoc, add_left_comm, add_comm]
    · simp [perfectPartitionOfFactorization, Multiset.mem_replicate] at h; omega
  · obtain ⟨hc, -⟩ | ⟨-, rfl⟩ := hcases
    · simp at hc; omega
    · exact ⟨q, 1, qs, hq, le_rfl, fun q hq => hqs q (by simp [hq]), by simp, by
        simp [add_right_comm]⟩

end

end MetaMathlibExt
