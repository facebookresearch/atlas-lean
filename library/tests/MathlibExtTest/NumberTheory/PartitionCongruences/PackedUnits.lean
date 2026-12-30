/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.PackedUnits

/-!
# A short geometric series modulo twenty-five
-/

open MathlibExt.PartitionCongruences.Packed

example : invert 5 20 (minus 5 20 1 (shift 5 20 1 1)) 10 = pack (fun _ ↦ 1) 20 :=
  by decide +kernel

example : pick 7 5 7 (dilate 7 35 7 (pack (fun i ↦ i) 5)) = pack (fun i ↦ i) 5 :=
  by decide +kernel
