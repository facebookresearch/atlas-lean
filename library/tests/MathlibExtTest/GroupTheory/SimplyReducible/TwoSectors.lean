/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.SimplyReducible.TwoSectors

open CategoryTheory MonoidalCategory BurnsidePaqb SimplyReducible

variable {G : Type} [Group G] [Fintype G] (S : Subgroup G)

example (i : Sector S 1) :
    ∑ j : Sector S 1, deg (rep j.val) * incidence (rep (Irr.triv G)) i j =
      deg (rep i.val) := by
  rw [(scalar_triv S).row_deg]
  rw [deg_triv, one_mul]

example (i : Sector S 1) :
    ∑ j : Sector S 1, deg (rep j.val) * incidence (rep (Irr.triv G)) j i =
      deg (rep (Irr.triv G)) * deg (rep i.val) := by
  exact (scalar_triv S).col_deg (fun _ => by simp) i
