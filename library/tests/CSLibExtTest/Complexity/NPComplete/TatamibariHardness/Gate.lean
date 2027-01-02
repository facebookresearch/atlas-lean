/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Gate

open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

example (a b : Bool) : Nonempty ((gate none).Fill (external [a, b]) (external [b, a])) := by
  have h := (gate_drives none).realizes.complete _ _ ⟨(a, b), trivial, rfl, rfl⟩
  simpa [update] using h

example (a b : Bool) : Nonempty ((stage 1 1 (some true)).Fill
    (external [a, false, true, b]) (external [a, true, true, b])) :=
  (stage_drives 1 1 (some true)).realizes.complete _ _
    ⟨([a], false, true, [b]), ⟨rfl, rfl⟩, rfl, rfl⟩

example : (stage 0 0 (some false)).width = 128 :=
  (stage_size 0 0 (some false)).1
