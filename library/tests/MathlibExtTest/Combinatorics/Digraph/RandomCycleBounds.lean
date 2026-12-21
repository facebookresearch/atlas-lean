/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.RandomCycleBounds

/-! A loop witnesses a cycle on a single vertex; with no vertices no cycle is possible. -/

example : ¬ (Digraph.mk' (fun _ _ : Unit => true)).IsAcyclic :=
  fun h => h.irrefl () rfl

example (G : Digraph (Fin 0)) : G.IsAcyclic := fun v => Fin.elim0 v
