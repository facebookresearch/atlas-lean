/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DirectedCycleForkCount

open InformationTheory Finset

-- A three-vertex digraph with one outgoing edge per vertex has at most three ordered triangles.
example (E : Fin 3 → Fin 3 → Prop) [DecidableRel E] (h : ∀ x, (univ.filter (E x)).card = 1) :
    (∑ x, ∑ y, ∑ z, if E x y ∧ E y z ∧ E z x then 1 else 0) ≤ 3 := by
  simpa [h] using directed_cycle_fork_count E
