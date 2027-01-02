/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitHardness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS: tests

The reduction sends a directed graph on `n` vertices, with a start `s` and an end `t`, to an
undirected path graph on `n * (2 * n + 2)` labels that has a Hamiltonian circuit exactly when the
directed graph has a Hamiltonian path from `s` to `t`.
-/

namespace CSLibExtTest.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitHardness

open MetaMathlibExt.Complexity.NPComplete UndirectedPathGraphHamiltonianCircuit
open Cslib.Complexity Cslib.Complexity.Karp

-- One vertex and no arcs: a circuit `0 - 1 - 2 - 3` through entry, link, slot and exit, and the
-- edge between link and exit.
example : instanceOf 1 (close 0 0 []) = (4, [(0, 1), (0, 3), (1, 3), (2, 1), (2, 3)]) := by
  decide +kernel

-- Closing a path from `0` to `1` drops the arcs into `0` and adds `1 → 0`.
example : close 0 1 [(1, 0), (0, 1), (0, 0)] = [(1, 0), (0, 1)] := by decide

-- The path `0 → 1` gives a Hamiltonian circuit.
example : (gadget 2 (close 0 1 [(0, 1)])).IsHamiltonian :=
  (hamiltonian_iff (by decide)).mp ⟨[0, 1], by simp [IsHamPath, Path.arc]⟩

-- With the arc reversed there is no path from `0` to `1`, and no Hamiltonian circuit.
example : ¬(gadget 2 (close 0 1 [(1, 0)])).IsHamiltonian := by
  rw [← hamiltonian_iff (by decide)]
  rintro ⟨p, -, hl, -, hh, ht, hc⟩
  match p, hl with
  | [u, v], _ => simp_all [Path.arc]

-- The unary input is read back, repeated arcs included.
example : pairs ([(2, 0), (1, 3), (2, 0)].flatMap fun e => [unary e.1, unary e.2]) =
    [(2, 0), (1, 3), (2, 0)] := by decide

-- SAT reduces to HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS, so the problem is NP-hard.
example : NPHard undirectedPathGraphHamiltonianCircuitDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_undirectedPathGraphHamiltonianCircuit

end CSLibExtTest.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitHardness
