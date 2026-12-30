/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.SimplyReducible.CharacterCounts

open CategoryTheory BurnsidePaqb SimplyReducible

variable {G : Type} [Group G] [Fintype G]

example (i : Irr G) : (∑ j : Irr G, pair (rep i) (rep j) ^ 2) = 1 := by
  simp_rw [sq]
  rw [sum_pair, pair_self]

example : deg (contr (rep (Irr.triv G))) = 1 := by
  rw [deg_contr, deg_triv]

example (V : FDRep ℂ G) : ∑ i : Irr G, deg (rep i) * pair (contr V) (rep i) = deg V := by
  rw [sum_deg, deg_contr]
