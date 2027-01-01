/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.PackedResidues

/-!
# Negative representatives modulo a prime square
-/

open MathlibExt.PartitionCongruences.Packed

local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

example : Residue 11 99 (-22) := by
  have h := (Residue.cast (p := 11) 22).neg.reduce
  norm_num at h
  exact h
