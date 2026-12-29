/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphsSatDecPolyManyOneRedHamiltonianCircuitChordalGraphs
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Connected
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Source

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open HamiltonianCycleUndirected (HamiltonianCycleUndirectedFeasible)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    hamiltonianCircuitThreeConnectedCubicBipartiteDec :=
  satDec_polyManyOneRed_hamiltonianCircuitThreeConnectedCubicBipartite

-- A one-vertex path closes to two directed vertices. It still gives a genuine
-- undirected Hamiltonian cycle after the expansion.
example : HamiltonianCycleUndirectedFeasible (render 2 (closed 0 0 1 [])) := by
  apply (Layout.tours (by decide : 2 ≤ 2) _).mp
  apply (close_iff (by decide : 0 < 1) (by decide : 0 < 1) []).mp
  exact ⟨[0], by simp [Cslib.Complexity.Karp.IsHamPath]⟩

-- The fixed no-instance used when decoding the input fails has no spanning path.
example : ¬ HamiltonianCycleUndirectedFeasible (render 3 (closed 0 0 2 [])) := by
  rw [← Layout.tours (by decide : 2 ≤ 3), ← close_iff (by decide : 0 < 2) (by decide : 0 < 2)]
  rw [← Cslib.Complexity.Karp.hamPathDec_encodeP]
  exact Bool.false_ne_true ∘ (Cslib.Complexity.Karp.hamPathDec_noHam.symm.trans ·)

-- Reframing preserves repeated arcs even when an endpoint exceeds the vertex bound.
example : HamiltonianCircuitChordalGraphs.reframe 0
    (Cslib.Complexity.Path.encodeP 0 0 1 [(0, 2), (0, 2)]) =
    let u (m : ℕ) := List.replicate m ([] : List Bool)
    BitstringEncoding.bitEncode (u 0, u 0, u 1, [(u 0, u 2), (u 0, u 2)]) := by
  rw [HamiltonianCircuitChordalGraphs.reframe_path]
  rfl

-- Duplicates do not change which contact is enabled. The other output is locked.
example : locked (closed 0 1 2 [(0, 1), (0, 1)]) (false, 0, Selector.leaf 1) = false := by
  decide

example : locked (closed 0 1 2 [(0, 1)]) (false, 0, Selector.leaf 0) = true := by
  decide

-- Connectivity does not depend on the presence of a tour.
example : (Layout.output 3 (fun _ _ => false)).IsVertexConnected 3 :=
  Layout.connected (by decide) _

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
