/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathChordalBipartiteDefs
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for HAMILTONIAN PATH on chordal bipartite graphs: definitions

Test cases for `C₄`, `C₆`, `K₃`, and `[true]` are adapted from
`CSLibExtTest.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitDefs`.

Tests in this file:
- Decoding characterization of `hamiltonianPathChordalBipartiteDec` on canonical encodings.
- Single-vertex graph `(1, [])`: accepted as a well-formed, feasible chordal bipartite instance.
- Square `C₄`: accepted as a well-formed, feasible chordal bipartite instance.
- Six-vertex chordal bipartite graph (`C₄` with two pendant edges): accepted as well-formed and
  feasible.
- Disconnected 2-vertex edgeless graph `(2, [])`: well-formed chordal bipartite, rejected as
  infeasible.
- Hexagon `C₆`: bipartite and feasible, rejected as malformed (contains induced `C₆`).
- Triangle `K₃`: feasible, rejected as malformed (not bipartite).
- Zero-vertex graph `(0, [])`: rejected as malformed (`0 < n` fails).
- Duplicate/reversed edge `(2, [(0, 1), (1, 0)])`: rejected as malformed.
- Undecodable bitstring `[true]`: rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathChordalBipartiteDefs

open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph HamiltonianPathUndirectedFeasible)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathChordalBipartite
  (hamiltonianPathChordalBipartiteDec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SimpleGraph

/-- Decoding characterization on canonical encodings. -/
example (i : HamiltonianPathUndirectedInstance) :
    hamiltonianPathChordalBipartiteDec (bitEncode i) = true ↔
      HamiltonianPathChordalBipartite.WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode]

private abbrev singleVertex : HamiltonianPathUndirectedInstance := (1, [])
private abbrev square : HamiltonianPathUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])
private abbrev tailedSquare : HamiltonianPathUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (1, 4)])
private abbrev twoIsolated : HamiltonianPathUndirectedInstance := (2, [])
private abbrev hexagon : HamiltonianPathUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)])
private abbrev triangle : HamiltonianPathUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])
private abbrev emptyGraph : HamiltonianPathUndirectedInstance := (0, [])
private abbrev reversedEdge : HamiltonianPathUndirectedInstance := (2, [(0, 1), (1, 0)])

private theorem card_lt_six_no_cycle {n : ℕ} (G : SimpleGraph (Fin n)) (hn : n < 6) (k : ℕ)
    (hk : 6 ≤ k) : ¬ (cycleGraph k).IsIndContained G :=
  fun ⟨e⟩ =>
    absurd (lt_of_le_of_lt (by simpa using Fintype.card_le_of_injective e e.injective) hn)
      (Nat.not_lt.mpr hk)

/-- Single-vertex graph `(1, [])` is accepted. -/
example : hamiltonianPathChordalBipartiteDec (bitEncode singleVertex) = true := by
  have hwf : HamiltonianPathChordalBipartite.WellFormed singleVertex :=
    ⟨by unfold HamiltonianPathUndirected.WellFormed; decide,
      ⟨Coloring.mk (fun _ => 0) fun {u v} h => by
        simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩,
      card_lt_six_no_cycle _ (by decide)⟩
  have hfeas : HamiltonianPathUndirectedFeasible singleVertex :=
    ⟨[0], by decide, by decide, fun v => by fin_cases v; decide, fun j hj => by simp at hj⟩
  simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hwf, hfeas]

/-- Square `C₄` is well-formed and feasible, hence accepted. -/
example : hamiltonianPathChordalBipartiteDec (bitEncode square) = true := by
  have hbip : (Graph square).IsBipartite :=
    ⟨Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} h hc => by
      have hc' := congrArg Fin.val hc
      fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h <;>
        simp at hc'⟩
  have hwf : HamiltonianPathChordalBipartite.WellFormed square :=
    ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, hbip,
      card_lt_six_no_cycle _ (by decide)⟩
  have hfeas : HamiltonianPathUndirectedFeasible square := by
    refine ⟨[0, 1, 2, 3], by decide, by decide, fun v => by fin_cases v <;> decide, fun j hj => ?_⟩
    have hj' : j < 3 := by simp at hj; omega
    interval_cases j <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hwf, hfeas]

/-- Six-vertex chordal bipartite graph (`C₄` with two pendant edges) is accepted. -/
example : hamiltonianPathChordalBipartiteDec (bitEncode tailedSquare) = true := by
  have hbip : (Graph tailedSquare).IsBipartite :=
    ⟨Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} h hc => by
      have hc' := congrArg Fin.val hc
      fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h <;>
        simp at hc'⟩
  have hnc : ∀ k, 6 ≤ k → ¬ (cycleGraph k).IsIndContained (Graph tailedSquare) := by
    rintro k hk ⟨f⟩
    have hle : k ≤ 6 := by
      have := Fintype.card_le_of_injective f f.injective
      simpa using this
    obtain rfl : k = 6 := by omega
    have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
    obtain ⟨x, hx⟩ := hsurj 0
    have h1 : (Graph tailedSquare).Adj 0 (f (x - 1)) := hx ▸ f.map_rel_iff.mpr (by
      rw [cycleGraph_adj]; exact Or.inl (sub_sub_cancel x 1))
    have h2 : (Graph tailedSquare).Adj 0 (f (x + 1)) := hx ▸ f.map_rel_iff.mpr (by
      rw [cycleGraph_adj]; exact Or.inr (add_sub_cancel_left x 1))
    have hne : f (x - 1) ≠ f (x + 1) := by
      intro h
      have hx' : x - 1 = x + 1 := f.injective h
      revert hx'
      fin_cases x <;> decide
    have huniq : ∀ v : Fin 6, (Graph tailedSquare).Adj 0 v → v = 1 := by
      intro v hv
      fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hv ⊢
    exact hne ((huniq _ h1).trans (huniq _ h2).symm)
  have hwf : HamiltonianPathChordalBipartite.WellFormed tailedSquare :=
    ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, hbip, hnc⟩
  have hfeas : HamiltonianPathUndirectedFeasible tailedSquare := by
    refine ⟨[0, 1, 2, 3, 4, 5], by decide, by decide, fun v => by fin_cases v <;> decide,
      fun j hj => ?_⟩
    have hj' : j < 5 := by simp at hj; omega
    interval_cases j <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hwf, hfeas]

/-- Disconnected 2-vertex graph `(2, [])` is well-formed chordal bipartite but infeasible. -/
example : HamiltonianPathChordalBipartite.WellFormed twoIsolated ∧
    hamiltonianPathChordalBipartiteDec (bitEncode twoIsolated) = false := by
  have hwf : HamiltonianPathChordalBipartite.WellFormed twoIsolated :=
    ⟨by unfold HamiltonianPathUndirected.WellFormed; decide,
      ⟨Coloring.mk (fun _ => 0) fun {u v} h => by
        simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩,
      card_lt_six_no_cycle _ (by decide)⟩
  have hnot : ¬ HamiltonianPathUndirectedFeasible twoIsolated := by
    rintro ⟨path, -, hlen, -, hstep⟩
    have h0 := hstep 0 (by simp [hlen])
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h0
  exact ⟨hwf, by simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hnot]⟩

/-- Hexagon `C₆` is bipartite and feasible, but rejected because it contains an induced `C₆`. -/
example : HamiltonianPathUndirectedFeasible hexagon ∧ (Graph hexagon).IsBipartite ∧
    ¬ HamiltonianPathChordalBipartite.WellFormed hexagon ∧
    hamiltonianPathChordalBipartiteDec (bitEncode hexagon) = false := by
  let hemb : cycleGraph 6 ↪g Graph hexagon :=
    ⟨⟨id, Function.injective_id⟩, fun {u v} => by
      fin_cases u <;> fin_cases v <;>
        simp [Graph, Cslib.Complexity.Karp.edgeGraph, cycleGraph_adj] <;> decide⟩
  have hbip : (Graph hexagon).IsBipartite :=
    ⟨Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} h hc => by
      have h' : (cycleGraph 6).Adj u v := hemb.map_rel_iff.mp h
      revert h' hc; fin_cases u <;> fin_cases v <;> decide⟩
  have hfeas : HamiltonianPathUndirectedFeasible hexagon := by
    refine ⟨[0, 1, 2, 3, 4, 5], by decide, by decide, fun v => by fin_cases v <;> decide,
      fun j hj => ?_⟩
    have hj' : j < 5 := by simp at hj; omega
    interval_cases j <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hnot : ¬ HamiltonianPathChordalBipartite.WellFormed hexagon :=
    fun h => h.2.2 6 le_rfl ⟨hemb⟩
  exact ⟨hfeas, hbip, hnot, by simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hnot]⟩

/-- Triangle `K₃` is feasible, but rejected as not bipartite. -/
example : HamiltonianPathUndirectedFeasible triangle ∧ ¬ (Graph triangle).IsBipartite ∧
    hamiltonianPathChordalBipartiteDec (bitEncode triangle) = false := by
  have hfeas : HamiltonianPathUndirectedFeasible triangle := by
    refine ⟨[0, 1, 2], by decide, by decide, fun v => by fin_cases v <;> decide, fun j hj => ?_⟩
    have hj' : j < 2 := by simp at hj; omega
    interval_cases j <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hnotbip : ¬ (Graph triangle).IsBipartite := by
    rintro ⟨c⟩
    have h01 : (c 0).val ≠ (c 1).val :=
      Fin.val_ne_of_ne (c.valid (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]))
    have h12 : (c 1).val ≠ (c 2).val :=
      Fin.val_ne_of_ne (c.valid (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]))
    have h02 : (c 0).val ≠ (c 2).val :=
      Fin.val_ne_of_ne (c.valid (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]))
    have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
    omega
  have hnot : ¬ HamiltonianPathChordalBipartite.WellFormed triangle := fun h => hnotbip h.2.1
  exact ⟨hfeas, hnotbip, by simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hnot]⟩

/-- Zero-vertex instance `(0, [])` is rejected as malformed. -/
example : hamiltonianPathChordalBipartiteDec (bitEncode emptyGraph) = false := by
  have hnot : ¬ HamiltonianPathChordalBipartite.WellFormed emptyGraph := by
    intro h; exact Nat.not_lt_zero 0 h.1.1
  simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hnot]

/-- Instance with reversed duplicate edge `(2, [(0, 1), (1, 0)])` is rejected as malformed. -/
example : hamiltonianPathChordalBipartiteDec (bitEncode reversedEdge) = false := by
  have hnot : ¬ HamiltonianPathChordalBipartite.WellFormed reversedEdge := by
    intro h
    exact (h.1.2.2 (0, 1) (by simp)).2.2.2 (by simp)
  simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hnot]

/-- Undecodable bitstring `[true]` is rejected. -/
example : hamiltonianPathChordalBipartiteDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [hamiltonianPathChordalBipartiteDec, h]

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathChordalBipartiteDefs
