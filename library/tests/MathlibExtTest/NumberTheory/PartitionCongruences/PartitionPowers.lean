/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.PartitionPowers

/-!
# Three higher-power congruences
-/

open MathlibExt.PartitionCongruences MetaMathlibExt

example : 25 ∣ partitionFunction 24 :=
  ramanujan_powers (p := 5) (k := 2) (.inl rfl) (by decide) (by decide)

example : 49 ∣ partitionFunction 243 :=
  ramanujan_powers (p := 7) (k := 3) (.inr (.inl rfl)) (by decide) (by decide)

example : 121 ∣ partitionFunction 116 :=
  ramanujan_powers (p := 11) (k := 2) (.inr (.inr rfl)) (by decide) (by decide)
