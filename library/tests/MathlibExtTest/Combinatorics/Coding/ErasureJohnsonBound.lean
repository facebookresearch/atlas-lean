/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ErasureJohnsonBound
import Mathlib.Tactic

namespace ErasureJohnsonBoundTest

open MathlibExt.Combinatorics.Coding.ErasureJohnson Finset

private abbrev W := Fin 4 → Bool
private def C : Finset W := univ.filter fun v ↦ (univ.filter fun i ↦ v i).card % 2 = 0
private def E : Finset (Fin 4) := {1,2,3}
private theorem sep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ hammingDist x y := by decide +kernel

-- The binary even-weight code has four completions for each possible visible first bit.
-- The erased-symbol count is three, beyond unique erasure correction, and the bound is sharp.
example : (completions C E (fun _ ↦ false)).card = 4 ∧
    (completions C E (fun _ ↦ true)).card = 4 := by decide +kernel

example (y : W) : ((completions C E y).card : ℝ) ≤ 4 := by
  have h := card_le_of_erased_le C E y (by decide) (by decide : 0 < 2) (g := 1 / 2)
    (by norm_num) sep (by norm_num [E])
  norm_num at h
  exact_mod_cast h

-- Erasing four positions reaches qd=(q−1)s and doubles this list, to eight words.
example : (completions C univ (fun _ ↦ false)).card = 8 := by decide +kernel

end ErasureJohnsonBoundTest
