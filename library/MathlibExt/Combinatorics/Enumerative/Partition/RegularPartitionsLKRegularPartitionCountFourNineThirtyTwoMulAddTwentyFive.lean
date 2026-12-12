/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLK
import Mathlib.Data.Nat.ModEq
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKRegularPartitionCountFourNineModTwelve

/-!
# Divisibility by four of `(4, 9)`-regular partition counts

This module proves that the number of `(4, 9)`-regular partitions of `32n + 25` is divisible
by four, as the case `α = 5` of `regularPartitionCount_four_nine_mod_twelve` reduced modulo four.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 15 (`jis-2025-25.6.1-thm-15`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **$b_{4,9}(32n + 25)$ is divisible by $4$.** Let $b_{4,9}(n)$ be the number of partitions of
$n$ with no part divisible by $4$ or by $9$. For every natural number $n$,
$b_{4,9}(32n + 25) \equiv 0 \pmod 4$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 15 (`jis-2025-25.6.1-thm-15`). -/
public theorem regularPartitionCount_four_nine_thirtyTwo_mul_add_twentyFive (n : ℕ) :
    regularPartitionCount 4 9 (32 * n + 25) ≡ 0 [MOD 4] := by
  simpa [Nat.add_assoc] using
    Nat.ModEq.of_dvd (by decide : 4 ∣ 12)
      (regularPartitionCount_four_nine_mod_twelve (α := 5) (by decide) n)

end

end MetaMathlibExt
