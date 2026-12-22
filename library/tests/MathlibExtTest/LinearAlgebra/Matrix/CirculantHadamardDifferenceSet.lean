/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CirculantHadamardDifferenceSet

/-! # Tests for the circulant Hadamard difference-set correspondence -/

open Finset Matrix

-- Both a singleton and its larger complement give Hadamard generators at order four.
-- Only the singleton is the normalized negative support in the existence criterion.
private abbrev H (D : Finset (ZMod 4)) :=
  circulant (fun x ↦ if x ∈ D then (-1 : ℤ) else 1)

example : (H {0}).IsHadamard ∧ (H ({0}ᶜ)).IsHadamard := by
  constructor <;> apply (isHadamard_circulant_sign_iff _).mpr <;> decide

-- The correct order and support size alone do not suffice: the interval of length six
-- at order sixteen has five differences equal to one, not two.
example : let D : Finset (ZMod 16) := {0, 1, 2, 3, 4, 5}
    D.card = 6 ∧ ¬ (circulant (fun x ↦ if x ∈ D then (-1 : ℤ) else 1)).IsHadamard := by
  dsimp only
  refine ⟨by decide, fun h ↦ ?_⟩
  have hbad := (isHadamard_circulant_sign_iff _).mp h 1 (by decide : (1 : ZMod 16) ≠ 0)
  revert hbad
  decide

-- Nine is a square but not four times a square.
example : ¬ ∃ v : ZMod 9 → ℝ, (circulant v).IsHadamard := by
  intro h
  obtain ⟨u, _, _, hu, _⟩ := (exists_isHadamard_circulant_iff_differenceSet (by decide)).mp h
  omega

-- The converse constructs an actual real sign matrix from the normalized order-four support.
example : ∃ v : ZMod 4 → ℝ, (circulant v).IsHadamard := by
  apply (exists_isHadamard_circulant_iff_differenceSet (by decide)).mpr
  exact ⟨1, {0}, by decide, by decide, by decide, by decide⟩
