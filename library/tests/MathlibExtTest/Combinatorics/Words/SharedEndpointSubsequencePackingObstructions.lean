/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.SharedEndpointSubsequencePackingObstructions
public meta import MathlibExt.Combinatorics.Words.SharedEndpointSubsequencePackingObstructions

import Mathlib.Tactic
open EchoPack

example : ¬packing 3 2 id := overlap.2.1
example : packing 0 0 id := (complete _ _ _ monotone_id).mpr ⟨by decide,by omega⟩

private def pairedWord (i : ℕ) : ℕ := if i < 2 then 0 else 2
example : packing 4 2 pairedWord := by
  apply (complete _ _ _ (by intro a b h; dsimp [pairedWord]; split_ifs <;> omega)).mpr
  refine ⟨by decide,?_⟩; intro i j ij hj; dsimp [pairedWord]; split_ifs <;> omega
