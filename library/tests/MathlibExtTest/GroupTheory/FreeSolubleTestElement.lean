/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeSolubleTestElement

/-!
# Test elements at the first derived length covered by Kourovka 14.88
-/

open MathlibExt.GroupTheory.FreeSolubleTestElementKourovka14Problem88Wanted

example : ∃ u : FreeSolubleGroupRankTwo 3,
    ∀ φ : FreeSolubleGroupRankTwo 3 →* FreeSolubleGroupRankTwo 3,
      φ u = u → ∃ e : MulAut (FreeSolubleGroupRankTwo 3), ∀ g, e g = φ g := by
  obtain ⟨u, hu⟩ := freeSolubleRankTwoHasTestElement_holds 3 (by decide)
  exact ⟨u, fun φ h => ⟨MulEquiv.ofBijective φ (hu φ h), fun _ => rfl⟩⟩
