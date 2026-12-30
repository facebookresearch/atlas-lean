/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.PackedEuler

/-!
# Sparse and reciprocal Euler coefficients
-/

open MathlibExt.PartitionCongruences.Packed

example : digit (eulerCode 11 650) 590 = 1 := by decide +kernel

example : digit (etaCode 11 25 121) 6 = 11 := by decide +kernel
