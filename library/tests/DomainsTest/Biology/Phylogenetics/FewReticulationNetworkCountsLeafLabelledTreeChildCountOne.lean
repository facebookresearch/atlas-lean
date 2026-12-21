/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsLeafLabelledTreeChildCountOne

/-!
# Tests for the count of leaf-labelled tree-child networks with one reticulation

Both conjuncts of
`WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.leafLabelledTreeChildCount_one`
are exercised: the closed form is evaluated for one, two, three and four leaves, and the value
$\tilde T_{1,3} = 21$ is read off directly.
-/

namespace DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsLeafLabelledTreeChildCountOne

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

/-- The second conjunct: three labelled leaves give `21` networks. -/
example : leafLabelledTreeChildCount 1 3 = 21 :=
  (leafLabelledTreeChildCount_one 1 le_rfl).2

/-- The closed form at one leaf: no network with one reticulation has a single leaf. -/
example : leafLabelledTreeChildCount 1 1 = 0 := by
  have h := (leafLabelledTreeChildCount_one 1 le_rfl).1
  rw [show Nat.choose (2 * 1) 1 = 2 by decide] at h
  norm_num at h
  exact_mod_cast h

/-- The closed form at two leaves gives `2` networks. -/
example : leafLabelledTreeChildCount 1 2 = 2 := by
  have h := (leafLabelledTreeChildCount_one 2 (by norm_num)).1
  rw [show Nat.choose (2 * 2) 2 = 6 by decide, show Nat.factorial 2 = 2 by decide] at h
  norm_num at h
  exact_mod_cast h

/-- The closed form at three leaves agrees with the second conjunct. -/
example : (leafLabelledTreeChildCount 1 3 : ℚ) = 21 := by
  have h := (leafLabelledTreeChildCount_one 3 (by norm_num)).1
  rw [show Nat.choose (2 * 3) 3 = 20 by decide, show Nat.factorial 3 = 6 by decide] at h
  norm_num at h
  exact h

/-- The closed form at four leaves gives `228` networks. -/
example : leafLabelledTreeChildCount 1 4 = 228 := by
  have h := (leafLabelledTreeChildCount_one 4 (by norm_num)).1
  rw [show Nat.choose (2 * 4) 4 = 70 by decide, show Nat.factorial 4 = 24 by decide] at h
  norm_num at h
  exact_mod_cast h

end DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsLeafLabelledTreeChildCountOne
