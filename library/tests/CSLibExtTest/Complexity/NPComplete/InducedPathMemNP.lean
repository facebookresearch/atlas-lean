/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import Mathlib.Data.Fin.VecNotation

/-!
# INDUCED PATH NP membership tests

The tests decide a star, whose longest induced paths have three vertices, an edgeless graph, which
has induced paths on one vertex only, an edge listed in both orientations and a noncanonical vertex
count, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.InducedPathMemNP

open SimpleGraph
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.InducedPath

-- The star with center `0` and leaves `1`, `2` and `3`, asking for an induced path on `K` vertices.
private def star (K : ℕ) : InducedPathInstance := (4, [(0, 1), (0, 2), (0, 3)], K)

-- Two vertices and no edge, asking for an induced path on `K` vertices.
private def edgeless (K : ℕ) : InducedPathInstance := (2, [], K)

-- `1 - 0 - 2` is an induced path of the star.
private theorem star_feasible : InducedPathFeasible (star 3) := by
  have hinj : Function.Injective (![1, 0, 2] : Fin 3 → Fin 4) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | simp at h
  refine ⟨3, le_rfl, ⟨{ toFun := (![1, 0, 2] : Fin 3 → Fin 4)
                        inj' := hinj
                        map_rel_iff' := ?_ }⟩⟩
  intro a b
  change (Graph (star 3)).Adj ((![1, 0, 2] : Fin 3 → Fin 4) a) ((![1, 0, 2] : Fin 3 → Fin 4) b) ↔ _
  fin_cases a <;> fin_cases b <;>
    simp [pathGraph_adj, Graph, Cslib.Complexity.Karp.edgeGraph, star]

private theorem star_accepted : inducedPathDec (bitEncode (star 3)) = true := by
  have hw : WellFormed (star 3) := by unfold WellFormed star; decide
  simp [inducedPathDec, bitDecode_bitEncode, hw, star_feasible]

-- A single vertex is an induced path on one vertex.
example : inducedPathDec (bitEncode (edgeless 1)) = true := by
  have hw : WellFormed (edgeless 1) := by unfold WellFormed edgeless; decide
  have hf : InducedPathFeasible (edgeless 1) := by
    refine ⟨1, le_rfl, ⟨{ toFun := fun _ => ⟨0, by decide⟩
                          inj' := fun a b _ => Subsingleton.elim a b
                          map_rel_iff' := ?_ }⟩⟩
    intro a b
    change (Graph (edgeless 1)).Adj ⟨0, _⟩ ⟨0, _⟩ ↔ _
    simp [pathGraph_adj, Fin.val_eq_zero]
  simp [inducedPathDec, bitDecode_bitEncode, hw, hf]

-- The graph has no edges, and a path on at least two vertices has one.
private theorem edgeless_infeasible : ¬ InducedPathFeasible (edgeless 2) := by
  have hbot : Graph (edgeless 2) = ⊥ := by
    ext u v
    constructor
    · rintro ⟨-, h | h⟩ <;> simp [edgeless] at h
    · exact fun h => h.elim
  rintro ⟨m, hm, h⟩
  change 2 ≤ m at hm
  rw [hbot] at h
  refine free_bot (fun he => ?_) h.isContained
  have h01 : (pathGraph m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp [pathGraph_adj]
  simp [he] at h01

private theorem edgeless_rejected : inducedPathDec (bitEncode (edgeless 2)) = false := by
  simp [inducedPathDec, bitDecode_bitEncode, edgeless_infeasible]

-- An edge listed in both orientations makes the instance malformed.
example : inducedPathDec
    (bitEncode ((4, [(0, 1), (1, 0)], 2) : InducedPathInstance)) = false := by
  have hw : ¬ WellFormed ((4, [(0, 1), (1, 0)], 2) : InducedPathInstance) := by
    unfold WellFormed; decide
  simp [inducedPathDec, bitDecode_bitEncode, hw]

-- The noncanonical payload `delimit [false, false]` encodes the vertex count `4`.
example : inducedPathDec (delimit [false, false] ++
    bitEncode (([(0, 1), (0, 2), (0, 3)], 3) : List (ℕ × ℕ) × ℕ)) = true := by
  have hd : bitDecode (α := InducedPathInstance) (delimit [false, false] ++
      bitEncode (([(0, 1), (0, 2), (0, 3)], 3) : List (ℕ × ℕ) × ℕ)) = some (star 3) := rfl
  rw [← star_accepted]
  simp [inducedPathDec, hd]

-- A verifier that NP membership provides accepts some certificate of the star, and no certificate
-- of polynomially bounded length of the edgeless graph.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ (∃ w, R (bitEncode (star 3), w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode (edgeless 2)).length →
        R (bitEncode (edgeless 2), w) = false := by
  obtain ⟨p, R, hR, h⟩ := inducedPath_mem_NP
  refine ⟨p, R, hR, ?_, fun w hw => ?_⟩
  · obtain ⟨w, -, hw⟩ := (h _).1 star_accepted
    exact ⟨w, hw⟩
  · by_contra hne
    have := (h _).2 ⟨w, hw, by simpa using hne⟩
    simp [edgeless_rejected] at this

end CSLibExtTest.Complexity.NPComplete.InducedPathMemNP
