/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.PackedDigits

/-!
# Coefficients without carries
-/

open MathlibExt.PartitionCongruences.Packed

example : digit (pack (fun i ↦ i + 1) 4 * pack (fun i ↦ i + 1) 4) 3 = 20 :=
  by decide +kernel

example : digit (pack (fun i ↦ if i = 500 then 121 else 0) 650) 500 = 121 :=
  by decide +kernel
