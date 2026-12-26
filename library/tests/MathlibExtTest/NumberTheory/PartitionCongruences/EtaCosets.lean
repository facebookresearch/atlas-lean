/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.EtaCosets

/-!
# An application of the coset test at level 49
-/

open scoped MatrixGroups
open CongruenceSubgroup MathlibExt.PartitionCongruences.Eta

example (P : SL(2, ℤ) → Prop)
    (one : P 1) (mul : ∀ g h, P g → P h → P (g * h))
    (test : ∀ g : SL(2, ℤ), valid 49 1 (g 0 0) (g 0 1) (g 1 0) (g 1 1) = true → P g)
    (γ : SL(2, ℤ)) (h : γ ∈ Gamma0 49) : P γ :=
  of_table (by decide) (by decide) (by decide) table49 P one mul test γ h
