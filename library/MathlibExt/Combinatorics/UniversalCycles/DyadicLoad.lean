/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.DyadicBlocks
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Summing actual opposite-face row counts along a binary partition
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem series (n L : ℕ) : (∑ j ∈ Finset.range L, n / 2 ^ j) ≤ 2 * n := by
  induction L generalizing n with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ']; simp only [pow_zero, Nat.div_one]
    have shift (j : ℕ) : n / 2 ^ (j + 1) = (n / 2) / 2 ^ j := by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 2]
    simp only [shift]; have h := ih (n / 2); omega

private theorem rounded (n L t j : ℕ) (ht : 0 < t) (small : 2 ^ L ≤ n) (hj : j ≤ L) :
    ((n + 2 ^ j - 1) / 2 ^ j) / (2 * t) ≤ (n / t) / 2 ^ j := by
  let q := 2 ^ j
  have qpos : 0 < q := Nat.pow_pos (by decide : 0 < 2)
  have qle : q ≤ n := (Nat.pow_le_pow_right (by decide) hj).trans small
  have atLeast : 1 ≤ n / q := (Nat.le_div_iff_mul_le qpos).mpr (by simpa using qle)
  have ceil : (n + q - 1) / q ≤ n / q + 1 :=
    (Nat.div_le_div_right (Nat.sub_le ..)).trans_eq (Nat.add_div_right _ qpos)
  have two : (n + q - 1) / q / 2 ≤ n / q := by omega
  change (n + q - 1) / q / (2 * t) ≤ (n / t) / q
  rw [← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul n t q, Nat.mul_comm t q,
    ← Nat.div_div_eq_div_mul]
  exact (Nat.le_div_iff_mul_le ht).mpr ((Nat.div_mul_le_self _ _).trans two)

/-- **Summed ceilings on an equitable binary tree.** With $2^L\le n$ and $t>0$, take
at each level its ceiling block size and divide by $2t$, rounding down. The sum over
all $L$ levels is at most $2\lfloor n/t\rfloor$, including when $L=0$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nested sets; dyadic accounting)][glockKuhnLoOsthus2023]. -/
public theorem sum_block_ceilings {n t L : ℕ} (ht : 0 < t) (small : 2 ^ L ≤ n) :
    (∑ j ∈ Finset.range L, ((n + 2 ^ j - 1) / 2 ^ j) / (2 * t)) ≤ 2 * (n / t) :=
  (Finset.sum_le_sum (fun _ hj ↦ rounded _ _ _ _ ht small (Finset.mem_range.mp hj).le)).trans
    (series _ _)

end MathlibExt.Combinatorics.UniversalCycles
