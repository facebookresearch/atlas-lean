/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

/-!
# Opposite boundaries and the special attachment
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

example : mode 1 1 [false, true] 0 0 = ⟨false, true, true, true, true, true⟩ := by decide

example : mode 3 3 [false, false, false, false, false, false, false, false, true, false]
    1 1 = ⟨true, false, false, false, false, false⟩ := by decide

example (v p : Z) : (place v ⟨p, p, .terminal⟩).wire = (0, 0) := by simp [place]
