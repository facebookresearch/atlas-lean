/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion

namespace MathlibExtTest.NumberTheory.GeneralizedHofstadterFIterateLeSucc

open MetaMathlibExt

-- Compute both iterates from the tabulated small values, where the inequality is strict.
example : (hofstadterF 2)^[2] 7 < (hofstadterF 3)^[2] 7 := by
  have h₂ :
      (((List.range 11).map (hofstadterF 2))[7]?, ((List.range 11).map (hofstadterF 2))[4]?) =
        (some 4, some 3) :=
    congrArg (fun l : List ℕ => (l[7]?, l[4]?)) hofstadterF_small_values.1
  have h₃ :
      (((List.range 11).map (hofstadterF 3))[7]?, ((List.range 11).map (hofstadterF 3))[5]?) =
        (some 5, some 4) :=
    congrArg (fun l : List ℕ => (l[7]?, l[5]?)) hofstadterF_small_values.2
  simp only [List.getElem?_map, List.getElem?_range (by decide : 7 < 11),
    List.getElem?_range (by decide : 4 < 11), List.getElem?_range (by decide : 5 < 11),
    Option.map_some, Prod.mk.injEq, Option.some.injEq] at h₂ h₃
  simp [Function.iterate_succ_apply, h₂.1, h₂.2, h₃.1, h₃.2]

-- At zero iterations both values are the input.
example : (hofstadterF 2)^[0] 7 = 7 ∧ (hofstadterF 3)^[0] 7 = 7 := by simp

example : (hofstadterF 2)^[2] 7 ≤ (hofstadterF 3)^[2] 7 :=
  hofstadterF_iterate_le_succ (k := 2) (by decide) 2 7

end MathlibExtTest.NumberTheory.GeneralizedHofstadterFIterateLeSucc
