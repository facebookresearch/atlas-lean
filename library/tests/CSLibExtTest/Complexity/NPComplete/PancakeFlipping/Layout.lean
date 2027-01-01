/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Layout

/-!
# A packed switch and the empty layout

With no rows, a single switch still uses all 57 positions. The empty
layout is feasible at zero cost.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : (program [⟨0, 0⟩] []).Perm (List.range' 1 57) :=
  program_perm (by simp [Columns.labels]) (by simp [Columns.Covers]) (by
    simp [Packed, Rows.sorted, Columns.sorted, segment])

example : PancakeFlippingFeasible (program [] [], budget (program [] [])) :=
  (program_feasible (by simp [Columns.labels]) (by simp [Columns.Covers])
    (n := 0) (by rfl)).mpr ⟨fun _ => false, by simp [Rows.Satisfied]⟩
