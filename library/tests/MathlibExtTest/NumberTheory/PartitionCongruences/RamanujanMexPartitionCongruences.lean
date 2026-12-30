/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.RamanujanMexPartitionCongruences

/-!
# Both mex moduli and the exponent at seven
-/

open MetaMathlibExt

example : mexPartitionNumber 50 50 (25 + ramanujanDelta 5 2) ≡ 0 [MOD 25] :=
  (ramanujan_mex_partition_congruences 2 2 1 (by decide) (by decide)).1

example : mexPartitionNumber 686 343 (ramanujanDelta 7 3) ≡ 0 [MOD 49] := by
  simpa using (ramanujan_mex_partition_congruences 3 1 0 (by decide) le_rfl).2.2.2.2.1

example : mexPartitionNumber 242 121 (242 + ramanujanDelta 11 2) ≡ 0 [MOD 121] :=
  (ramanujan_mex_partition_congruences 2 1 2 (by decide) le_rfl).2.2.2.2.2
