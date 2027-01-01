/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitBipartiteSatDecPolyManyOneRedHamiltonianCircuitBipartite
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for SAT reducing to HAMILTONIAN CIRCUIT for bipartite graphs

We restate the reduction, unpack it into an explicit polynomial-time map, derive NP-hardness of
HAMILTONIAN CIRCUIT for bipartite graphs, and check the decision problem on concrete instances:
the 4-cycle is accepted, while the triangle (Hamiltonian but not bipartite) and an instance with
no vertices are rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitBipartite

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitBipartite
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

/-- The frozen statement, restated. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec hamiltonianCircuitBipartiteDec :=
  satDec_polyManyOneRed_hamiltonianCircuitBipartite

/-- The reduction gives a polynomial-time map that preserves acceptance in both directions. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = true ↔ hamiltonianCircuitBipartiteDec (f x) = true := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_hamiltonianCircuitBipartite
  exact ⟨f, hf, fun x => by rw [he x]⟩

/-- Composing with the Cook–Levin theorem: HAMILTONIAN CIRCUIT for bipartite graphs is NP-hard. -/
example : Cslib.Complexity.NPHard hamiltonianCircuitBipartiteDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_hamiltonianCircuitBipartite

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`. -/
abbrev cycle4 : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- The triangle `0 - 1 - 2 - 0`. -/
abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

theorem cycle4_adj (u v : Fin 4) (h : (u.val + 1) % 4 = v.val) : (Graph cycle4).Adj u v := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert u v
  decide

theorem cycle4_parity (u v : Fin 4) (h : (Graph cycle4).Adj u v) : u.val % 2 ≠ v.val % 2 := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  revert u v
  decide

/-- The decision problem accepts the 4-cycle, which is bipartite and Hamiltonian. -/
example : hamiltonianCircuitBipartiteDec (bitEncode cycle4) = true := by
  simp only [hamiltonianCircuitBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, by decide, ?_⟩
  · unfold MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected.WellFormed
    decide
  · refine ⟨SimpleGraph.Coloring.mk (fun i => ⟨i.val % 2, by omega⟩) ?_⟩
    intro i j hij eq
    exact cycle4_parity i j hij (congrArg Fin.val eq)
  · let p : (Graph cycle4).Walk 0 3 :=
      .cons (cycle4_adj 0 1 rfl) (.cons (cycle4_adj 1 2 rfl) (.cons (cycle4_adj 2 3 rfl) .nil))
    have hp : p.IsHamiltonian := by
      intro a
      fin_cases a <;> rfl
    exact hp.isHamiltonian_of_adj (cycle4_adj 3 0 rfl).symm (by decide)

/-- The decision problem rejects the triangle: it is Hamiltonian but not bipartite. -/
example : hamiltonianCircuitBipartiteDec (bitEncode triangle) = false := by
  rw [Bool.eq_false_iff]
  simp only [hamiltonianCircuitBipartiteDec, bitDecode_bitEncode, ne_eq, decide_eq_true_eq]
  rintro ⟨⟨-, ⟨c⟩⟩, -⟩
  have adj (u v : Fin 3) (h : u ≠ v) : (Graph triangle).Adj u v := by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    revert u v
    decide
  have h₁ : (c 0).val ≠ (c 1).val := fun h => c.valid (adj 0 1 (by decide)) (Fin.ext h)
  have h₂ : (c 1).val ≠ (c 2).val := fun h => c.valid (adj 1 2 (by decide)) (Fin.ext h)
  have h₃ : (c 0).val ≠ (c 2).val := fun h => c.valid (adj 0 2 (by decide)) (Fin.ext h)
  have := (c 0).isLt
  have := (c 1).isLt
  have := (c 2).isLt
  omega

/-- The decision problem rejects an instance without vertices, which is not well formed. -/
example : hamiltonianCircuitBipartiteDec
    (bitEncode ((0, []) : HamiltonianCycleUndirectedInstance)) = false := by
  rw [Bool.eq_false_iff]
  simp only [hamiltonianCircuitBipartiteDec, bitDecode_bitEncode, ne_eq, decide_eq_true_eq]
  rintro ⟨⟨⟨h, -⟩, -⟩, -⟩
  exact Nat.lt_irrefl 0 h

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitBipartite
