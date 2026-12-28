/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionModFiveTwelve

/-!
# Examples of Liang's overpartition congruences
-/

open MetaMathlibExt

example : 512 ∣ Nat.card (Nat.Overpartition (3 ^ 15 * 53)) :=
  (overpartition_three_pow_congr_zero_mod_512 1 2).1

example : 512 ∣ Nat.card (Nat.Overpartition (3 ^ 15 * 61)) :=
  (overpartition_three_pow_congr_zero_mod_512 1 2).2
