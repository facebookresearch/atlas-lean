/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Sketching.LayeredWeightedMinhash
import Mathlib.Tactic

/-! # Minimum-rank sketches of integer-weighted sets

Tests for `pick`, `layers` and the full-tag collision count on small tag sets. -/

open Cslib.Bioinformatics.Sketching.LayeredWeightedMinhash Finset
namespace LayeredWeightedMinhashTest
-- For one key with respective weights one and two, only the first of the two layers is
-- common. If the second layer is ranked first, the projected keys agree but the tags do not.
private def s : Finset (Fin 2) := {0}
private def t : Finset (Fin 2) := univ
example : pick (Equiv.swap 0 1) s (by decide) = 0 ∧ pick (Equiv.swap 0 1) t (by decide) = 1 := by
  decide +kernel
example : 2 * #{σ : Equiv.Perm (Fin 2) | pick σ s (by decide) = pick σ t (by decide)} = 2 := by
  decide +kernel
-- The key with weight zero contributes no tag at all.
example : #(layers 3 (![0,2] : Fin 2 → ℕ)) = 2 := by decide +kernel
end LayeredWeightedMinhashTest
