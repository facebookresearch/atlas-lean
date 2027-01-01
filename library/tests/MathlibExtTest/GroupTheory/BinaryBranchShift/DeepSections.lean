/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.DeepSections

/-! Prescribe a swap in a deep section of the branching subgroup. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example : ∃ v : List Bool, ∃ g ∈ branch, act g (v ++ [true]) = v ++ [false] := by
  obtain ⟨n, hn⟩ := deep_full branch
  let v := List.replicate n true
  obtain ⟨g, hg, hv, he⟩ := hn v (by simp [v]) (gen a)
  exact ⟨v, g, hg, by simp [act_append, hv, he, act_cons, pass]⟩

example : ∃ g : Γ, act g [true, false] = [true, false] ∧
    act g [false, false] = [false, true] := by
  obtain ⟨g, hg, ht⟩ := opposite_flip true [false]
  exact ⟨g, hg, ht false⟩
