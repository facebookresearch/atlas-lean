/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscentToDescentBijection

/-! # Tests for the ascent-to-descent bijection -/

namespace MetaMathlibExt

-- A target with repeated letters and descents at the first and last possible positions.
example : ∃! x : List ℕ, x.Perm [0, 2, 2, 0] ∧
    ((Finset.range (x.length - 1)).filter fun i => x.getD i 0 < x.getD (i + 1) 0).image
      (· + 1) = {1, 3} ∧ ascentToDescentRearrangement x = [2, 0, 2, 0] := by
  have h := ascentToDescentRearrangement_bijOn [0, 2, 2, 0] {1, 3}
  obtain ⟨x, hx, he⟩ := h.surjOn (a := [2, 0, 2, 0]) ⟨List.Perm.swap 0 2 [2, 0], by decide⟩
  exact ⟨x, ⟨hx.1, hx.2, he⟩, fun z hz => h.injOn ⟨hz.1, hz.2.1⟩ hx (hz.2.2.trans he.symm)⟩

-- The empty word also lies in the fibre for the empty set of positions.
example : ∃ x : List ℕ, x.Perm [] ∧ ascentToDescentRearrangement x = [] := by
  obtain ⟨x, hx, he⟩ := (ascentToDescentRearrangement_bijOn [] ∅).surjOn (a := [])
    ⟨.refl _, by decide⟩
  exact ⟨x, hx.1, he⟩

end MetaMathlibExt
