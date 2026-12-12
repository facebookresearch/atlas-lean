/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModFour

/-!
# Divisibility by four of odd designated-summand partition counts

The theorem `oddDesignatedSummandsCount_four_pow_mul_six_mul_add_five` proves the
congruence for all natural exponents and indices. The four-scaling step comes from
`oddDesignatedSummandsCount_four_mul_mod_four`; induction reduces the family to the
known congruence at `6n + 5`.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 8.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **$PD_2(4^\alpha (6n+5))$ is divisible by 4.** Let $PD_2(n)$ be the number of partitions of $n$
with designated summands in which every part is odd. For all $\alpha \ge 0$ and $n \ge 0$,
$PD_2(4^\alpha (6n + 5)) \equiv 0 \pmod 4$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 8
(`integers-2024-A16-thm-8`). -/
public theorem oddDesignatedSummandsCount_four_pow_mul_six_mul_add_five (α n : ℕ) :
    oddDesignatedSummandsCount (4 ^ α * (6 * n + 5)) ≡ 0 [ZMOD 4] := by
  induction α with
  | zero => simpa using (oddDesignatedSummandsCount_odd_args_mod_four n).2.2
  | succ α ih =>
    rw [pow_succ, mul_comm (4 ^ α) 4, mul_assoc]
    exact (oddDesignatedSummandsCount_four_mul_mod_four (4 ^ α * (6 * n + 5))).trans ih

end

end MetaMathlibExt
