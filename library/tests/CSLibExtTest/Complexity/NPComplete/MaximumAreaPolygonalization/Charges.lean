/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Charges

/-!
# The wire is first and each port contributes two points
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open Layout

example (x y a c : Z) : neighbors ⟨x, y, .corner a c⟩ = [y, a, c] := rfl

example (b : ℕ) (s : Site) (x y a : Z) :
    (ordinary ⟨b, s, [⟨x, y, .bend a⟩]⟩).length = 4 := rfl
