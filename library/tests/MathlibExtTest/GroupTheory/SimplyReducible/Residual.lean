/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.SimplyReducible.Residual

open CategoryTheory BurnsidePaqb SimplyReducible

variable {G : Type} [Group G] [Fintype G] (N : Subgroup G) [Fintype N]

example (V : FDRep ℂ G) [Simple V] (h : ¬Active N.subtype V) :
    0 < pair (pull N.subtype V) (rep (Irr.triv N)) := by
  rw [trivial_count _ _ h]
  exact deg_pos V

example [Group.IsPerfect N] (a : Irr N) (h : deg (rep a) = 1) : a = Irr.triv N := by
  by_contra hn
  exact (type_deg a hn).ne h.symm

example [Nontrivial N] : ∃ i : Irr G, Active N.subtype (rep i) := by
  obtain ⟨i, hi, _⟩ := exists_min_active (N := N)
  exact ⟨i, hi⟩
