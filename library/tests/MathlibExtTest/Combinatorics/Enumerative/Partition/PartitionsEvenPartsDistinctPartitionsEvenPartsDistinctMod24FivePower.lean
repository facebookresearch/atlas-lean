/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PartitionsEvenPartsDistinctPartitionsEvenPartsDistinctMod24FivePower

/-!
# Tests for the power-of-five congruence modulo 24 for partitions with distinct even parts

The congruence is checked at `k = 1`, `n = 0` (arguments `7` and `178`) and at `k = 2`, `n = 1`
(arguments `16` and `10078`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace PartitionsEvenPartsDistinctPartitionsEvenPartsDistinctMod24FivePower

open MetaMathlibExt

example : distinctEvenPartsCount 7 ≡ distinctEvenPartsCount 178 [MOD 24] :=
  partitionsEvenPartsDistinct_mod24_five_power 1 0 le_rfl

example : distinctEvenPartsCount 16 ≡ distinctEvenPartsCount 10078 [MOD 24] :=
  partitionsEvenPartsDistinct_mod24_five_power 2 1 (by decide)

end PartitionsEvenPartsDistinctPartitionsEvenPartsDistinctMod24FivePower
end MathlibExtTest.Combinatorics.Enumerative.Partition
