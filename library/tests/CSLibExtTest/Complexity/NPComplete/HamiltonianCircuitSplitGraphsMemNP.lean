/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphsMemNP
import Mathlib.Tactic.FinCases

/-!
# HAMILTONIAN CIRCUIT on split graphs belongs to NP: tests

The tests check:
1. `hamiltonianCircuitSplitGraphs_mem_NP` has the stated NP membership type;
2. the triangle `K₃` (complete split graph with empty independent set) is accepted;
3. a 4-vertex split graph with clique `{0, 1, 2}` and independent vertex `3` adjacent to `0` and
   `1` (Hamiltonian cycle `0 - 3 - 1 - 2 - 0`) is accepted;
4. the 3-vertex star (a split graph with no Hamiltonian cycle) is well-formed and rejected;
5. the 4-cycle `C₄` (a Hamiltonian graph that is not a split graph) is feasible as an undirected
   instance, fails `WellFormed`, and is rejected;
6. degenerate and malformed inputs are rejected: empty graph `(0, [])`, 2-vertex edge
   `(2, [(0, 1)])`, self-loop, reversed duplicate edge, out-of-range endpoint, and undecodable
   bitstring `[true]`;
7. a non-canonical bitstring encoding of `K₃` (writing `2` as `[false]`) is accepted;
8. the polynomial-time verifier given by `hamiltonianCircuitSplitGraphs_mem_NP` accepts some short
   certificate for the 4-vertex split graph and rejects every short certificate for both the
   3-vertex star and `C₄`.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitSplitGraphsMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphs

-- 1. The theorem has the stated type.
example : hamiltonianCircuitSplitGraphsDec ∈ Cslib.Complexity.NP :=
  hamiltonianCircuitSplitGraphs_mem_NP

private abbrev k3 : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (0, 2)])

private abbrev split4 : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 3)])

private abbrev star3 : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (0, 2)])

private abbrev c4 : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

-- 2. The triangle K₃ is accepted.
private theorem k3_accepted : hamiltonianCircuitSplitGraphsDec (bitEncode k3) = true := by
  classical
  simp only [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [HamiltonianCycleUndirected.WellFormed], ⟨Finset.univ, ?_, ?_⟩⟩,
    ⟨by decide, ?_⟩⟩
  · intro u _ v _ huv
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, k3]
  · intro u hu; simp at hu
  · rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by decide), Fintype.card_fin]
    refine ⟨SimpleGraph.Copy.mk ⟨id, ?_⟩ Function.injective_id⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp_all [SimpleGraph.cycleGraph_adj, Graph, Cslib.Complexity.Karp.edgeGraph, k3]

example : hamiltonianCircuitSplitGraphsDec (bitEncode k3) = true :=
  k3_accepted

-- 3. The 4-vertex split graph with clique {0, 1, 2} and independent set {3} is accepted.
private theorem split4_accepted : hamiltonianCircuitSplitGraphsDec (bitEncode split4) = true := by
  classical
  simp only [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [HamiltonianCycleUndirected.WellFormed], ⟨{0, 1, 2}, ?_, ?_⟩⟩,
    ⟨by decide, ?_⟩⟩
  · intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, split4]
  · intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> simp_all
  · rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by decide), Fintype.card_fin]
    let f : Fin 4 → Fin 4
      | 0 => 0
      | 1 => 3
      | 2 => 1
      | 3 => 2
    have hfinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f]
    refine ⟨SimpleGraph.Copy.mk ⟨f, ?_⟩ hfinj⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp_all [f, SimpleGraph.cycleGraph_adj, Graph, Cslib.Complexity.Karp.edgeGraph, split4]

example : hamiltonianCircuitSplitGraphsDec (bitEncode split4) = true :=
  split4_accepted

-- 4. The 3-vertex star is a well-formed split graph with no Hamiltonian cycle, so it is rejected.
private theorem star3_rejected : hamiltonianCircuitSplitGraphsDec (bitEncode star3) = false := by
  classical
  simp only [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, -, hham⟩
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by decide), Fintype.card_fin] at hham
  obtain ⟨φ⟩ := hham
  have h12 : ¬ (Graph star3).Adj 1 2 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, star3]
  have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp φ.injective
  obtain ⟨a, ha⟩ := hsurj 1
  obtain ⟨b, hb⟩ := hsurj 2
  have hab : a ≠ b := fun h => by subst h; rw [ha] at hb; exact absurd hb (by decide)
  have hcadj : (SimpleGraph.cycleGraph 3).Adj a b := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hadj : (Graph star3).Adj (φ a) (φ b) := φ.toHom.map_rel hcadj
  rw [ha, hb] at hadj
  exact h12 hadj

example : HamiltonianCircuitSplitGraphs.WellFormed star3 ∧
    hamiltonianCircuitSplitGraphsDec (bitEncode star3) = false := by
  classical
  refine ⟨⟨by simp [HamiltonianCycleUndirected.WellFormed], ⟨{0}, ?_, ?_⟩⟩, star3_rejected⟩
  · intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> simp_all
  · intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, star3]

-- 5. The 4-cycle C₄ is Hamiltonian, not a split graph, and rejected.
private theorem c4_not_split : ¬ DominatingSetSplitGraphs.IsSplitGraph (Graph c4) := by
  rintro ⟨C, hclq, hind⟩
  have h02 : ¬ (Graph c4).Adj 0 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, c4]
  have h13 : ¬ (Graph c4).Adj 1 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, c4]
  have h01 : (Graph c4).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, c4]
  have h12 : (Graph c4).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, c4]
  have h23 : (Graph c4).Adj 2 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, c4]
  have h30 : (Graph c4).Adj 3 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, c4]
  by_cases h0 : (0 : Fin 4) ∈ C
  · have h2 : (2 : Fin 4) ∉ C := fun h2 => h02 (hclq h0 h2 (by decide))
    by_cases h1 : (1 : Fin 4) ∈ C
    · have h3 : (3 : Fin 4) ∉ C := fun h3 => h13 (hclq h1 h3 (by decide))
      exact hind (by simpa using h2) (by simpa using h3) (by decide) h23
    · exact hind (by simpa using h1) (by simpa using h2) (by decide) h12
  · by_cases h1 : (1 : Fin 4) ∈ C
    · have h3 : (3 : Fin 4) ∉ C := fun h3 => h13 (hclq h1 h3 (by decide))
      exact hind (by simpa using h3) (by simpa using h0) (by decide) h30
    · exact hind (by simpa using h0) (by simpa using h1) (by decide) h01

private theorem c4_rejected : hamiltonianCircuitSplitGraphsDec (bitEncode c4) = false := by
  classical
  simp [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode,
    HamiltonianCircuitSplitGraphs.WellFormed, c4_not_split]

example : HamiltonianCycleUndirectedFeasible c4 ∧
    ¬ HamiltonianCircuitSplitGraphs.WellFormed c4 ∧
    hamiltonianCircuitSplitGraphsDec (bitEncode c4) = false := by
  refine ⟨⟨by decide, ?_⟩, fun h => c4_not_split h.2, c4_rejected⟩
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by decide), Fintype.card_fin]
  refine ⟨SimpleGraph.Copy.mk ⟨id, ?_⟩ Function.injective_id⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd hab (by decide)
    | simp [Graph, Cslib.Complexity.Karp.edgeGraph, c4]

-- 6. Degenerate and malformed instances are rejected.
example : hamiltonianCircuitSplitGraphsDec
    (bitEncode ((0, []) : HamiltonianCycleUndirectedInstance)) = false := by
  classical
  simp [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode,
    HamiltonianCircuitSplitGraphs.WellFormed, HamiltonianCycleUndirected.WellFormed]

example : hamiltonianCircuitSplitGraphsDec
    (bitEncode ((2, [(0, 1)]) : HamiltonianCycleUndirectedInstance)) = false := by
  classical
  simp [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode,
    HamiltonianCycleUndirectedFeasible]

example : hamiltonianCircuitSplitGraphsDec
    (bitEncode ((3, [(0, 0), (0, 1), (1, 2), (0, 2)]) : HamiltonianCycleUndirectedInstance)) =
    false := by
  classical
  simp [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode,
    HamiltonianCircuitSplitGraphs.WellFormed, HamiltonianCycleUndirected.WellFormed]

example : hamiltonianCircuitSplitGraphsDec
    (bitEncode ((3, [(0, 1), (1, 0), (1, 2), (0, 2)]) : HamiltonianCycleUndirectedInstance)) =
    false := by
  classical
  simp [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode,
    HamiltonianCircuitSplitGraphs.WellFormed, HamiltonianCycleUndirected.WellFormed]

example : hamiltonianCircuitSplitGraphsDec
    (bitEncode ((3, [(0, 1), (1, 2), (0, 3)]) : HamiltonianCycleUndirectedInstance)) = false := by
  classical
  simp [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode,
    HamiltonianCircuitSplitGraphs.WellFormed, HamiltonianCycleUndirected.WellFormed]

example : hamiltonianCircuitSplitGraphsDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitSplitGraphsDec, h]

-- 7. A non-canonical encoding of K₃ (using `[false]` for `2`) decodes to K₃ and is accepted.
private def rawNonCanonK3 : List Bool :=
  delimit (encodeNat 3) ++
    (delimit (delimit [] ++ [true]) ++
      delimit (delimit [true] ++ [false]) ++
      delimit (delimit [] ++ [false]))

private theorem decode_rawNonCanonK3 :
    bitDecode (α := HamiltonianCycleUndirectedInstance) rawNonCanonK3 = some k3 := by
  decide +kernel

example : hamiltonianCircuitSplitGraphsDec rawNonCanonK3 = true := by
  have hk := k3_accepted
  simp only [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode] at hk
  simp only [hamiltonianCircuitSplitGraphsDec, decode_rawNonCanonK3, hk]

-- 8. The verifier given by NP membership accepts a short certificate for `split4` and rejects
-- every short certificate for `star3` and `c4`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode split4).length ∧
      R (bitEncode split4, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode star3).length →
      R (bitEncode star3, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode c4).length →
      R (bitEncode c4, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := hamiltonianCircuitSplitGraphs_mem_NP
  refine ⟨p, R, hR, (h _).mp split4_accepted, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode star3, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [star3_rejected] at ha
      contradiction
  · cases hr : R (bitEncode c4, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [c4_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitSplitGraphsMemNP
