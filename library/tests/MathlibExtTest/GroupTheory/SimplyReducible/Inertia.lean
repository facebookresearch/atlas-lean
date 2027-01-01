/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.SimplyReducible.Inertia

open CategoryTheory BurnsidePaqb SimplyReducible

variable {G : Type} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]

example [Fintype N] : inertia (rep (Irr.triv N)) = ⊤ := by
  apply top_unique
  intro g _ t
  exact (char_triv _).trans (char_triv _).symm

example [Fintype N] :
    ∑ i : Irr G, deg (rep i) * pair (pull N.subtype (rep i)) (rep (Irr.triv N)) =
      N.index := by
  rw [regular_sum]
  rw [deg_triv, mul_one]

example (i : Irr G) (U : FDRep ℂ N) [Simple U] (h : 0 < pair (pull N.subtype (rep i)) U) :
    (inertia U).index ∣ deg (rep i) := by
  obtain ⟨X, _, _, hX⟩ := exists_piece U i h
  exact ⟨deg X, hX⟩
