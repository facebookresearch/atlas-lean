/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction of SAT to HAMILTONIAN CIRCUIT on `k`-regular graphs

The first tests evaluate the construction on small digraphs, at both ends of the range of the
filler. The last one runs a single reduction on formulas whose path instances are degenerate: no
clause, an empty clause, and a clause that holds both literals of a variable.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitRegularHardness

open Cslib.CookLevin Cslib.Complexity.Karp Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRegular

-- The numbers of neighbours in the graph of a digraph on `N` vertices.
private def degrees (k N : ℕ) (A : ℕ → ℕ → Bool) : List ℕ :=
  (List.range ((k + 3) * N)).map fun a =>
    ((List.range ((k + 3) * N)).filter fun b => keep k N A a b || keep k N A b a).length

-- Two vertices with an arc each way: one arc in and one arc out, so three edges of the filler
-- are missing for `k = 4`, and four for `k = 5`.
example : degrees 4 2 (fun y z => decide (y ≠ z)) = List.replicate 14 4 ∧
    degrees 5 2 (fun y z => decide (y ≠ z)) = List.replicate 16 5 := by decide +kernel

-- Three vertices with all nine arcs, loops included: a single edge is missing for `k = 4`.
example : degrees 4 3 (fun _ _ => true) = List.replicate 21 4 := by decide +kernel

-- Without balance the graph is not regular: vertex 0 has two arcs out and one arc in.
example : degrees 4 2 (fun y _ => decide (y = 0)) ≠ List.replicate 14 4 := by decide +kernel

-- The formula `x₀ ∧ ¬x₀` gives a digraph with 11 vertices, split into 29. The spare arcs make
-- it balanced, with degrees 1, 2 and 3.
example :
    let φ : CNF := [[(0, true)], [(0, false)]]
    let A := split φ.length (hpT φ.length (hamVars φ).length) (hamEdges φ)
    let N := size φ.length (hpT φ.length (hamVars φ).length + 1)
    ∀ y < N, ((List.range N).filter fun z => A y z).length = indeg N A y ∧
      1 ≤ indeg N A y ∧ indeg N A y ≤ 3 := by decide +kernel

example (k : ℕ) (hk : 4 ≤ k) : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hamiltonianCircuitRegularDec k (f (encodeCNF [])) = true ∧
    hamiltonianCircuitRegularDec k (f (encodeCNF [[]])) = false ∧
    hamiltonianCircuitRegularDec k (f (encodeCNF [[(3, true), (3, false)]])) = true ∧
    hamiltonianCircuitRegularDec k (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    hamiltonianCircuitRegularDec k (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_hamiltonianCircuitRegular k hk
  have no {φ : CNF} (hφ : ¬ CNFSat φ) :
      hamiltonianCircuitRegularDec k (f (encodeCNF φ)) = false := by
    rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    exact hφ
  have yes {φ : CNF} (hφ : CNFSat φ) :
      hamiltonianCircuitRegularDec k (f (encodeCNF φ)) = true := by
    rwa [← h, satDec_encodeCNF]
  refine ⟨f, hf, yes ⟨fun _ => true, by simp⟩, no (by simp [CNFSat]),
    yes ⟨fun _ => true, by simp⟩, no (by simp [CNFSat]), ?_⟩
  rw [← h]
  exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitRegularHardness
