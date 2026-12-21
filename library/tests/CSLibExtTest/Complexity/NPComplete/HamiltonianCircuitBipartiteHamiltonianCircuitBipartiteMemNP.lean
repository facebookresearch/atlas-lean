/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitBipartiteHamiltonianCircuitBipartiteMemNP

/-!
# Certificate tests for bipartite HAMILTONIAN CIRCUIT
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitBipartite

open SimpleGraph
open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode)

/-- The square `0 - 1 - 2 - 3 - 0`. -/
private abbrev square : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- The path `0 - 1 - 2` with a fourth, isolated vertex `3`. -/
private abbrev pathAndPoint : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2)])

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- A graph on `Fin n` is bipartite when the parity of its vertices is a proper coloring. -/
private theorem isBipartite_of_parity {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ u v, G.Adj u v → (u : ℕ) % 2 ≠ (v : ℕ) % 2) : G.IsBipartite :=
  ⟨Coloring.mk (fun v => (⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
    (fun {u v} huv heq => h u v huv (congrArg Fin.val heq))⟩

/-- The square is well formed: the parity coloring is proper. -/
private theorem square_wellFormed : WellFormed square := by
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, isBipartite_of_parity ?_⟩
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle is not bipartite: two colors cannot separate three pairwise adjacent
vertices. -/
private theorem triangle_not_bipartite : ¬ (Graph triangle).IsBipartite := by
  rintro ⟨c⟩
  have h01 := c.valid (show (Graph triangle).Adj 0 1 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have h12 := c.valid (show (Graph triangle).Adj 1 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have h02 := c.valid (show (Graph triangle).Adj 0 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  generalize c 0 = a at h01 h02
  generalize c 1 = b at h01 h12
  generalize c 2 = d at h12 h02
  revert a b d
  decide

/-- The square is feasible, with the Hamiltonian cycle `0, 1, 2, 3, 0`. -/
private theorem square_feasible : HamiltonianCycleUndirectedFeasible square := by
  have h01 : (Graph square).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph square).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h23 : (Graph square).Adj 2 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h30 : (Graph square).Adj 3 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by decide, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil))), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- A walk that starts at the isolated vertex `3` never leaves it. -/
private theorem pathAndPoint_walk_stays {u v : Fin 4} (p : (Graph pathAndPoint).Walk u v) :
    u = 3 → v = 3 := by
  induction p with
  | nil => exact id
  | cons h _ _ =>
    rintro rfl
    revert h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The path with an isolated vertex is not Hamiltonian: it is not connected. -/
private theorem pathAndPoint_not_feasible : ¬ HamiltonianCycleUndirectedFeasible pathAndPoint := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 3 0
  exact absurd (pathAndPoint_walk_stays p rfl) (by decide)

/-- The polynomial-time verifier has a bounded witness for the square and no bounded witness
for the disconnected graph, the odd cycle, a repeated edge, or a truncated encoding. -/
example :
    ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      Cslib.Complexity.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode square).length ∧ R (bitEncode square, w)) ∧
      (∀ x ∈ [bitEncode pathAndPoint, bitEncode triangle,
        bitEncode (α := HamiltonianCycleUndirectedInstance) (4, [(0, 1), (0, 1)]), [true]],
        ¬ ∃ w, w.length ≤ p.eval x.length ∧ R (x, w)) := by
  obtain ⟨p, R, hR, h⟩ := hamiltonianCircuitBipartite_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, ?_⟩
  · simp [hamiltonianCircuitBipartiteDec, square_wellFormed, square_feasible]
  · intro x hx
    rw [← h]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [hamiltonianCircuitBipartiteDec, pathAndPoint_not_feasible]
    · have hw : ¬ WellFormed triangle := fun hw => triangle_not_bipartite hw.2
      simp [hamiltonianCircuitBipartiteDec, hw]
    · have hw : ¬ WellFormed (4, [(0, 1), (0, 1)]) := fun hw =>
        absurd hw.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)
      simp [hamiltonianCircuitBipartiteDec, hw]
    · have hd : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
      simp [hamiltonianCircuitBipartiteDec, hd]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitBipartite
