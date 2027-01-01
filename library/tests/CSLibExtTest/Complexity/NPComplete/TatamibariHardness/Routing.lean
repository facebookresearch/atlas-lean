/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Routing

open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

example (a b : Bool) : Nonempty ((splitFirst 1).Fill
    (tracks [a, b] ++ List.replicate 24 none) (tracks [a, a, b])) :=
  (split_drive 1).realizes.complete _ _ ⟨(a, [b]), ⟨trivial, rfl⟩, rfl, rfl⟩

example (a b c d e : Bool) : Nonempty ((mergeFirst 3).Fill
    (tracks [a, b, c, d, e]) (tracks [!(a && b), c, d, e] ++ List.replicate 24 none)) :=
  (merge_drive 3).realizes.complete _ _ ⟨((a, b), [c, d, e]), rfl, rfl, rfl⟩

example : (splitFirst 0).width = 48 ∧ (mergeFirst 3).width = 120 :=
  ⟨(operation_size 0).1, (operation_size 3).2.2.1⟩
