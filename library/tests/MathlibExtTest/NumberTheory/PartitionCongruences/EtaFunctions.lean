/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.EtaFunctions

/-!
# Two specializations of the eta quotient transformation
-/

open scoped MatrixGroups UpperHalfPlane
open MathlibExt.PartitionCongruences.Eta CongruenceSubgroup

example (g : SL(2, ℤ)) (h : g ∈ Gamma0 121) (z : ℍ) :
    quotient 121 (g • z) = quotient 121 z := by
  simpa only [pow_one] using quotient_invariant (by decide) (by decide) (by decide) table121 g h z

example (g : SL(2, ℤ)) (h : g ∈ Gamma0 11) (z : ℍ) :
    quotient 11 (g • z) ^ 12 = quotient 11 z ^ 12 :=
  quotient_invariant (by decide) (by decide) (by decide) prime_tables.2.2 g h z
