/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.GlaubermanZStar
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# A noncentral isolated involution in the symmetry group of a triangle

Apply the unrestricted theorem to a reflection and show that the odd normal subgroup
it supplies contains a particular nonidentity commutator.
-/

open DihedralGroup MathlibExt.GroupTheory.GlaubermanZStarWanted.GroupTheory

example : ∃ N : Subgroup (DihedralGroup 3), N.Normal ∧ Odd (Nat.card N) ∧
    r 1 * sr 0 * (r 1)⁻¹ * (sr 0)⁻¹ ∈ N ∧
      (r 1 : DihedralGroup 3) * sr 0 * (r 1)⁻¹ * (sr 0)⁻¹ ≠ 1 := by
  obtain ⟨N, hn, ho, h⟩ := glauberman_zStar (DihedralGroup 3) (sr 0) (by decide) (by decide)
    (by decide)
  exact ⟨N, hn, ho, h (r 1), by decide⟩
