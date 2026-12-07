/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicOddProgressions
public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriples
public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicEightModSixteen
public import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesTwoModFourArgs
public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesFourMulArgs
public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesF1SqTwoDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesF1CubeThreeDissection

/-!
# Congruences for overcubic partition triples

Statements from S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar,
*Divisibility Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80.

`bt(n)` counts overcubic partition triples of `n`: ordered triples of overcubic partitions
(Kim's overlined cubic partitions) with total size `n`. Its generating function is
`∑ bt(n) q^n = f_4^3 / (f_1^6 f_2^3)`, where `f_k = (q^k; q^k)_∞` is `qEulerProduct k`,
written `𝔣 k` below. We define `bt(n)` as the `n`th coefficient of that quotient in `ℤ⟦X⟧`
(the denominator has constant coefficient `1`, so it is a unit). The paper's `E_k` is `f_k`.
Products of `f_k` are stated with denominators cleared.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

-- The odd-index progressions are proved in `OvercubicOddProgressions`; those below are even.

end

end MetaMathlibExt
