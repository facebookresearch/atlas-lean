/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.FrobeniusPartitions
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Combinatorics.Enumerative.Partition.FrobeniusPartitionsFourRepetitionsFrobeniusPartitionRepCountFourFourMulAddThreeModTwo

/-!
# Evenness of Frobenius partitions of `2N + 1` with four repetitions

For positive natural numbers `N` not divisible by five, `φ₄(2N + 1)` is even.
The proof uses the parity results for weights `4n + 3` and `4n + 1`.

## References

* Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4 Repetitions*,
  INTEGERS 25 (2025), Article A17, Theorem 3.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **$\varphi_4(2N+1)$ is even when $5 \nmid N$.** Let $\varphi_4(n)$ be the number of generalized
Frobenius partitions of $n$ in which each integer appears at most $4$ times in each row. For every
positive integer $N$ not divisible by $5$, $\varphi_4(2N + 1) \equiv 0 \pmod 2$.

Source: Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4
Repetitions*, INTEGERS 25 (2025), Article A17, Theorem 3 (`integers-2025-A17-thm-3`). -/
public theorem frobeniusPartitionRepCount_four_two_mul_add_one_mod_two {N : ℕ}
    (hN : 0 < N) (h5 : ¬ 5 ∣ N) :
    frobeniusPartitionRepCount 4 (2 * N + 1) ≡ 0 [MOD 2] := by
  by_cases hZero : N = 0
  · exact (Nat.ne_of_gt hN hZero).elim
  · rcases Nat.mod_two_eq_zero_or_one N with hEven | hOdd
    · have hNdiv : N = 2 * (N / 2) := by omega
      have hNotOdd : ¬ frobeniusPartitionRepCount 4 (4 * (N / 2) + 1) % 2 = 1 := by
        intro h
        obtain ⟨k, hk⟩ := (frobeniusPartitionRepCount_four_four_mul_add_one_mod_two (N / 2)).mp h
        apply h5
        apply Int.natCast_dvd_natCast.mp
        refine ⟨k * (3 * k + 1), ?_⟩
        calc
          (N : ℤ) = 2 * ((N / 2 : ℕ) : ℤ) := by
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using
              congrArg (fun n : ℕ => (n : ℤ)) hNdiv
          _ = 5 * (k * (3 * k + 1)) := by simpa only [mul_assoc] using hk
      have hWeight : 2 * N + 1 = 4 * (N / 2) + 1 := by omega
      rw [hWeight]
      change frobeniusPartitionRepCount 4 (4 * (N / 2) + 1) % 2 = 0 % 2
      have hRem := Nat.mod_lt (frobeniusPartitionRepCount 4 (4 * (N / 2) + 1)) (by decide : 0 < 2)
      omega
    · have hWeight : 2 * N + 1 = 4 * (N / 2) + 3 := by omega
      rw [hWeight]
      exact frobeniusPartitionRepCount_four_four_mul_add_three_mod_two (N / 2)

end

end MetaMathlibExt
