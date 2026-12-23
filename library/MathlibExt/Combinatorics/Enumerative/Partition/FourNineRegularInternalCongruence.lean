/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLK
import Mathlib.Data.ZMod.Basic
-- The even-coefficient extraction is already proved in the modulo-twelve argument.
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKRegularPartitionCountFourNineModTwelve

/-! # An internal congruence for partitions avoiding multiples of four and nine

Taking the even coefficients twice returns the same series modulo four. The modulo-twelve
argument already identifies the corresponding coefficients in $\mathbb Z/4\mathbb Z$.
See [Saikia and Sellers, Theorem 13, p. 7](https://cs.uwaterloo.ca/journals/JIS/VOL28/Sellers/sellers79.pdf#page=7).
-/

namespace MetaMathlibExt

/-- **An internal congruence modulo $4$ for $b_{4,9}$.** Let $b_{4,9}(n)$ be the number of
partitions of $n$ with no part divisible by $4$ or by $9$. For every natural number $n$,
$b_{4,9}(16n + 1) \equiv b_{4,9}(4n + 1) \pmod 4$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 13 (`jis-2025-25.6.1-thm-13`). -/
public theorem regularPartitionCount_four_nine_internal_mod_four (n : ℕ) :
    regularPartitionCount 4 9 (16 * n + 1) ≡ regularPartitionCount 4 9 (4 * n + 1) [MOD 4] :=
  (ZMod.natCast_eq_natCast_iff _ _ 4).mp (internal_mod_four n)

end MetaMathlibExt
