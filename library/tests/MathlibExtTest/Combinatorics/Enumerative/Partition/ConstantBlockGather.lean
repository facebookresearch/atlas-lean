/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.ConstantBlockGather

open MetaMathlibExt.ConstantBlockGather

example : ¬ IsConstant 0 := by
  rintro ⟨x, m, hm, h⟩
  have := congrArg Multiset.card h
  simp only [Multiset.card_zero, Multiset.card_replicate] at this
  exact hm.ne this

example : group {{1}, {1}, {2, 2}} 1 = {1, 1} := by decide

example : gather (fun i : Fin 2 => if i.val = 0 then {1, 1} else {2}) =
    {{1}, {1}, {2, 2}} := by decide

example : gather (fun _ : Fin 0 => 0) = 0 := by decide
