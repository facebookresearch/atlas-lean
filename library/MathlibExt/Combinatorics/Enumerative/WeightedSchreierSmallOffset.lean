/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeightedSchreier
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Fin
import MathlibExt.Combinatorics.Enumerative.WeightedSchreierSplit

/-!
# Weighted Schreier counts for small offsets

If `k ≥ l + 2`, an admissible subset omitting `k` in `[1,k+l]` can also be counted with
`k` inserted. Closing the gap at `k` does not change admissibility: a member below the gap
is unchanged, and a set with all members above the gap has at most `l` members.

## References

* Hùng Việt Chu and Zachary Louis Vasseur, *Weighted Schreier-type Sets and the
  Fibonacci Sequence*, The Fibonacci Quarterly 62 (2024), no. 4, pp. 305–315,
  Theorem 1.4 (p. 307; proof p. 313) and Proposition 3.5 (pp. 311–312).
  https://www.mathstat.dal.ca/FQ/Papers/62-4/chu08302024rev.pdf
* Hùng Việt Chu, *The Fibonacci Sequence and Schreier-Zeckendorf Sets*, Journal of Integer
  Sequences 22 (2019), Article 19.6.5, pp. 1–12, Theorem 1 (the count `D_n` cited in
  Chu and Vasseur's proof of Proposition 3.5).
  https://cs.uwaterloo.ca/journals/JIS/VOL22/Chu2/chu9.html
-/

namespace MetaMathlibExt

open Finset

/-- **Weighted Schreier counts equal twice a Fibonacci number for small offsets.** Let
$a_{k,n}$ be the weighted Schreier count and let $F_n$ denote the Fibonacci numbers, with
$F_0 = 0$ and $F_1 = 1$. For all $k, \ell \ge 0$ with $k \ge \ell + 2$, we have
$a_{k,k+\ell} = 2F_{k+\ell}$.

Source: Hùng Việt Chu and Zachary Louis Vasseur, *Weighted Schreier-type Sets and the
Fibonacci Sequence*, The Fibonacci Quarterly 62 (2024), no. 4, Theorem 1.4
(`fq-2024-chu08302024rev-thm-1.4`). -/
public theorem weightedSchreierCount_add_of_le {k l : ℕ} (hkl : l + 2 ≤ k) :
    weightedSchreierCount k (k + l) = 2 * Nat.fib (k + l) := by
  induction l generalizing k with
  | zero => exact weightedSchreierCount_diag (by omega)
  | succ l ih =>
    rw [Nat.add_succ, weightedSchreierCount_recurrence (by omega) (by omega) (by omega),
      Nat.succ_sub_one, show (k + l).succ - 2 = k - 1 + l by omega,
      ih (by omega), ih (by omega), show k + l = k - 1 + l + 1 by omega,
      Nat.fib_add_two, Nat.mul_add, Nat.add_comm]

end MetaMathlibExt
