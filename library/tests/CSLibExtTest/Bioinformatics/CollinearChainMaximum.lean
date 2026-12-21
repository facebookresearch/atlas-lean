/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.CollinearChainMaximum

/-! # Boundary cases for collinear chain maxima -/

namespace Cslib.Bioinformatics.CollinearChaining.Tests

private def diagonal (i : ℕ) : Anchor := ⟨i, i, 50⟩

-- Even an adjacent predecessor is excluded by a zero gap limit.
example : (scoreTable 0 (-1) [diagonal 2, diagonal 1]).ret =
    [(diagonal 2, 50), (diagonal 1, 50)] := by decide

-- The maximum at the fifth endpoint meets the inclusive threshold exactly.
example :
    let anchors := [diagonal 5, diagonal 4, diagonal 3, diagonal 2, diagonal 1]
    IsGreatest {t : ℤ | ∃ rest : List Anchor, (∀ u ∈ rest, u ∈ anchors) ∧
      (diagonal 5 :: rest).IsChain (fun b a => Admissible 25 a b) ∧
      ((diagonal 5 :: rest).map Anchor.weight).sum +
        (-1 : ℤ) * ((List.zipWith gaps rest (diagonal 5 :: rest)).sum : ℕ) = t} 250 := by
  intro anchors
  have h := scoreTable_isGreatest_and_time_le_sq 25 (-1) anchors
    (by decide +revert) (by decide +revert) (by decide +revert) (by decide)
  obtain ⟨s, hs, hmax⟩ := h.1 (diagonal 5) List.mem_cons_self
  have he : 250 = s := (hs 250).mp (by unfold anchors; decide)
  exact he.symm ▸ hmax

end Cslib.Bioinformatics.CollinearChaining.Tests
