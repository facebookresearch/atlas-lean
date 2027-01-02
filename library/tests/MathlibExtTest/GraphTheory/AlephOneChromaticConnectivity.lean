/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.AlephOneChromaticConnectivity

open MathlibExt.GraphTheory.AlephOneChromaticInfinitelyConnectedErdosProblem1067Wanted

-- The condition is vacuous when there are no distinct endpoints.
example {V : Type} [Subsingleton V] (G : SimpleGraph V) : IsInfinitelyConnected G :=
  fun u v h => (h (Subsingleton.elim u v)).elim

-- In a countably infinite complete graph, use a fresh intermediate vertex for each path.
example : IsInfinitelyConnected (⊤ : SimpleGraph ℕ) := by
  intro u v huv
  let w (i : ℕ) := u + v + i + 1
  have hu (i : ℕ) : u ≠ w i := by unfold w; omega
  have hv (i : ℕ) : w i ≠ v := by unfold w; omega
  let P (i : ℕ) : (⊤ : SimpleGraph ℕ).Walk u v :=
    .cons ((SimpleGraph.top_adj _ _).mpr (hu i)) (.cons ((SimpleGraph.top_adj _ _).mpr (hv i)) .nil)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i j he
    have h := congrArg SimpleGraph.Walk.support he
    simpa [P, w] using h
  · intro i
    simp [SimpleGraph.Walk.isPath_def, P, hu, hv, huv]
  · intro i j hij a ha hb
    simp [P] at ha hb
    unfold w at ha hb
    omega

example : ¬ alephOneChromaticHasInfinitelyConnectedSubgraph :=
  alephOneChromaticHasInfinitelyConnectedSubgraph_refuted
