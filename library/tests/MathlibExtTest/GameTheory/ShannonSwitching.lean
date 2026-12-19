/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ShannonSwitching

open MathlibExt.GameTheory.ShannonSwitching

-- A 1×2 board has a single vertical edge; the first reinforcement already joins the terminals.
example : ShortWin (endpoints 0) .bottom .top {Sum.inl (0, 0)} ∅ := by
  rw [ShortWin]; left
  exact Joined.edge (ends := endpoints 0) (e := Sum.inl (0, 0)) (Finset.mem_singleton_self _)

-- On the 2×3 board this route uses two different columns and the inner horizontal edge.
private def bend : Set (Edge 1) := {Sum.inl (0, 0), Sum.inr (0, 0), Sum.inl (1, 1)}

example : Joined (endpoints 1) bend .bottom .top := by
  have lo := Joined.edge (ends := endpoints 1) (edges := bend) (e := Sum.inl (0, 0)) (by simp [bend])
  have across := Joined.edge (ends := endpoints 1) (edges := bend) (e := Sum.inr (0, 0)) (by simp [bend])
  have hi := Joined.edge (ends := endpoints 1) (edges := bend) (e := Sum.inl (1, 1)) (by simp [bend])
  exact (lo.trans across).trans hi
