/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.SubgroupDescent

/-! A finitely generated subgroup and a graph with just one vertex. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter Diagram

example : Tame (Subgroup.closure {gen a, gen b * gen c}) :=
  tame_of_fg ((Subgroup.fg_iff _).mpr ⟨_, rfl, (Set.finite_singleton _).insert _⟩)

private def emptyGraph : Diagram Unit Empty := ⟨Empty.elim, Empty.elim, Empty.elim⟩

example : Tame (emptyGraph.loops ()) :=
  Spans.tame (G := emptyGraph) (u := ()) (fun _ => ⟨[], .nil _⟩)
