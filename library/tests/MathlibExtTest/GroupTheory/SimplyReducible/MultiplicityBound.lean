/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.SimplyReducible.MultiplicityBound

open CategoryTheory MonoidalCategory BurnsidePaqb SimplyReducible

variable {G : Type} [Group G] [Finite G]
  (mf : ∀ V W U : FDRep ℂ G, Simple V → Simple W → Simple U → pair (V ⊗ W) U ≤ 1)

include mf

example (H : Subgroup G) (X Y Z : FDRep ℂ H) [Simple Y] [Simple Z]
    (h : ∀ i : Irr G, 0 < pair (pull H.subtype (rep i)) X → H.index ≤ deg (rep i)) :
    pair (X ⊗ Y) Z ≤ deg X := by
  simpa only [one_mul] using restriction_bound mf X Y Z (k := 1)
    (fun i hi => by rw [mul_one]; exact h i hi)

example [Group.IsPerfect G] : Subsingleton G := by
  have h : (⊤ : Subgroup G) = ⊥ := no_perfect_normal mf
  have he (g : G) : g = 1 := by
    have hg : g ∈ (⊤ : Subgroup G) := Subgroup.mem_top g
    rw [h] at hg
    exact hg
  exact ⟨fun x y => (he x).trans (he y).symm⟩
