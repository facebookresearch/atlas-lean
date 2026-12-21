/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.PolynomialHierarchyCollapse

/-!
# Tests for the collapse of the polynomial hierarchy to a level

Two coinciding levels absorb every higher existential level, and a hierarchy that does not
collapse to a level separates that level's existential and universal classes.
-/

public section

namespace CSLibExtTest.Complexity.KeyTheorems.PolynomialHierarchyCollapse

open Cslib.Complexity.Classes Cslib.PolynomialHierarchyCollapseWanted

example (h : SigmaK 1 = PiK 1) : PH = SigmaK 1 :=
  ph_eq_SigmaK_of_SigmaK_eq_PiK 1 le_rfl h

example (h : SigmaK 2 = PiK 2) : SigmaK 5 ⊆ SigmaK 2 := by
  rw [← ph_eq_SigmaK_of_SigmaK_eq_PiK 2 (by norm_num) h]
  exact Set.subset_iUnion SigmaK 5

example (h : SigmaK 3 = PiK 3) : PiK 3 ⊆ PH := by
  rw [ph_eq_SigmaK_of_SigmaK_eq_PiK 3 (by norm_num) h, h]

example (i : ℕ) (hi : 1 ≤ i) (h : PH ≠ SigmaK i) : SigmaK i ≠ PiK i :=
  fun heq => h (ph_eq_SigmaK_of_SigmaK_eq_PiK i hi heq)

end CSLibExtTest.Complexity.KeyTheorems.PolynomialHierarchyCollapse
