/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.SimplyReducible.Evaluation

open CategoryTheory MonoidalCategory BurnsidePaqb SimplyReducible

variable {G : Type} [Group G] [Finite G] {N : Subgroup G} [N.Normal] (U : FDRep ℂ N)
  [Simple U] (X : FDRep ℂ (inertia U)) [Simple X]

example (h : 0 < pair (pull (inside U) X) U) (x : (proj U).ker) :
    (FDRep.of (action U)).character x.val * (multiplicitySpace U X).character x.val =
      (deg X : ℂ) := by
  change ((FDRep.of (action U)).character * (multiplicitySpace U X).character) x.val = _
  rw [← FDRep.char_tensor, evaluation_char U X h, char_pull,
    show proj U x.val = 1 from x.property, FDRep.char_one]

example (h : deg X = deg U) (hu : 0 < pair (pull (inside U) X) U) :
    deg (multiplicitySpace U X) = 1 := by
  apply Nat.eq_of_mul_eq_mul_right (deg_pos U)
  rw [deg_multiplicitySpace, ← inertia_deg U X hu, one_mul, h]

example {H : Type} [Group H] [Finite H] {f : G →* H}
    (hf : Function.Surjective f) (i : Sector f.ker 1) :
    ∃ Y : FDRep ℂ H, Simple Y ∧ deg Y = deg (rep i.val) := by
  obtain ⟨Y, hs, he⟩ := descend hf i.property
  refine ⟨Y, hs, ?_⟩
  rw [← he]
