/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.VertexSeparator
meta import CSLibExt.Algorithms.Lean.Graph.VertexSeparator
import Mathlib.Combinatorics.SimpleGraph.Star
meta import Mathlib.Combinatorics.SimpleGraph.Star

/-! # Split-network and word-RAM layout tests on finite simple graphs -/

namespace Cslib.Algorithms.Lean.Graph.VertexSeparator

open EdmondsKarp

private def result {n : ℕ} (G : SimpleGraph (Fin n)) [adj : DecidableRel G.Adj]
    (Z A B : Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  let c := capacity G Z A B
  let S := residualCut c (edmondsKarp c (source n) (sink n)) (source n)
  (extract Z S, side S)

#guard result (⊥ : SimpleGraph (Fin 0)) ∅ ∅ ∅ = (∅, ∅)
-- The singleton path forces deletion of the common terminal, unless already deleted.
#guard result (⊥ : SimpleGraph (Fin 1)) ∅ {0} {0} = ({0}, ∅)
#guard result (⊥ : SimpleGraph (Fin 1)) {0} {0} {0} = (∅, ∅)
-- Distinct surviving sides, and a bottleneck on the sink side of a complete graph.
#guard result (⊥ : SimpleGraph (Fin 2)) ∅ {0} {1} = (∅, {0})
#guard result (⊤ : SimpleGraph (Fin 3)) ∅ {0, 1} {2} = ({2}, {0, 1})
#guard result (⊤ : SimpleGraph (Fin 4)) {3} {0, 1} {1, 2} = ({0, 1}, ∅)

-- A nonterminal bottleneck, both before and after deleting the centre.
#guard result (SimpleGraph.starGraph (0 : Fin 5)) ∅ {1, 2} {3, 4} = ({0}, {1, 2})
#guard result (SimpleGraph.starGraph (0 : Fin 5)) {0} {1, 2} {3, 4} = (∅, {1, 2})

example : capacity (⊤ : SimpleGraph (Fin 2)) ∅ {0} {1} (outlet 1) (inlet 0) = 3 := by
  decide

example : capacity (⊤ : SimpleGraph (Fin 2)) {0} {0} {1} (outlet 1) (inlet 0) = 0 := by
  decide

#guard List.ofFn (input (⊤ : SimpleGraph (Fin 2)) {1} {0} {0, 1} 4) =
  [2, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0]

-- A zero residual matrix on two nodes already fits the initial four zero cells.
example : DenseTrace [] (fun _ : Fin 0 => (0 : BitVec 2)) 4 0 (fun _ _ : Fin 2 => 0)
    0 1 (zeroFlow 2) := by
  refine ⟨0, id, strictMono_id, rfl, by simp, ?_⟩
  intro i
  have hi : i = 0 := by omega
  subst i
  refine ⟨_, rfl, fun u v => ⟨by omega, ?_⟩⟩
  simp [residualAmount, zeroFlow]

#print axioms residualCut_spec

end Cslib.Algorithms.Lean.Graph.VertexSeparator
