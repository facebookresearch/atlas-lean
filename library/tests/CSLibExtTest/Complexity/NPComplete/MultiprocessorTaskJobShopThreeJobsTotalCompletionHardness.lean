/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletionHardness

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec multiprocessorTaskJobShopThreeJobsTotalCompletionDec :=
  satDec_polyManyOneRed_multiprocessorTaskJobShopThreeJobsTotalCompletion

example : multiprocessorTaskJobShopThreeJobsTotalCompletionDec (bitEncode (shop [] 0)) = true :=
  (shop_iff [] 0 rfl).2 ⟨[], List.Sublist.slnil, rfl⟩

example : multiprocessorTaskJobShopThreeJobsTotalCompletionDec
    (bitEncode (shop [0, 4, 2, 2] 4)) = true :=
  (shop_iff [0, 4, 2, 2] 4 rfl).2 ⟨[2, 2], by decide, rfl⟩

example : multiprocessorTaskJobShopThreeJobsTotalCompletionDec (bitEncode (shop [2] 1)) = false := by
  cases h : multiprocessorTaskJobShopThreeJobsTotalCompletionDec (bitEncode (shop [2] 1))
  · rfl
  · obtain ⟨l, hl, hs⟩ := (shop_iff [2] 1 rfl).1 h
    rcases List.sublist_cons_iff.mp hl with hl | ⟨l', rfl, hl'⟩
    · have he : l = [] := List.sublist_nil.mp hl
      simp [he] at hs
    · have he : l' = [] := List.sublist_nil.mp hl'
      simp [he] at hs

example : multiprocessorTaskJobShopThreeJobsTotalCompletionDec [true] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion
