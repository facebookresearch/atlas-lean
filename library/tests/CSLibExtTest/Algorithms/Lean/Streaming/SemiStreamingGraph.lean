/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Streaming.SemiStreamingGraph
import Batteries.Tactic.Lint

/-! # Tests for the semi-streaming graph model -/

open MathlibExt.Probability.Streaming.Graph

/-- An edge of the four-vertex path, with its smaller endpoint first in the written pair.

Sources: Test fixture. -/
private def pathEdge (i : Fin 3) : Edge (Fin 4) :=
  ⟨s(i.castSucc, i.succ), fun h => by
    have hv := congrArg Fin.val (Sym2.mk_isDiag_iff.mp h)
    exact Nat.ne_of_lt (Nat.lt_succ_self i.val) hv⟩

-- A delete followed by a compensating insert still fails at the first prefix.
example : ¬ IsDynamic [(pathEdge 0, false), (pathEdge 0, true)] := by
  intro h
  have hp := h 1 (by decide) (pathEdge 0).val
  simp [MathlibExt.Probability.Streaming.Graph.multiplicity] at hp

-- An insertion, deletion and reinsertion is legal at all four prefixes.
example : IsDynamic [(pathEdge 0, true), (pathEdge 0, false), (pathEdge 0, true)] := by
  intro k hk e
  have hk' : k ≤ 3 := hk
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> by_cases he : (pathEdge 0).val = e <;>
    simp [MathlibExt.Probability.Streaming.Graph.multiplicity, he]

-- Passes preserve order, including the boundary before each replay.
example : passInputs 2 [false, true] =
    [(0, none), (0, some false), (0, some true), (1, none), (1, some false), (1, some true)] := by
  decide

-- Even a single bad graph rules out an exact guarantee, irrespective of its space bound.
example : ¬ IsMaximalMatchingSize (⊥ : SimpleGraph (Fin 0)) 1 := by
  rintro ⟨M, -, -, -, h⟩
  cases M with
  | nil => norm_num at h
  | cons e _ => exact Fin.elim0 e.1

-- The two orders on this path need not yield the same *size*: middle edge first gives one,
-- outer edges first gives two. Check the neighborhood scan used by the machine's proof.
open Cslib.Algorithms.Lean.TimeM in
example : (approxVertexCover (V := Fin 4) [(1, 2), (0, 1), (2, 3)]).ret.card = 2 ∧
    (approxVertexCover (V := Fin 4) [(0, 1), (2, 3), (1, 2)]).ret.card = 4 := by decide

example : HasSemiStreamingSpace greedyMatchingSize.{0} (fun _ => 1) :=
  greedyMatchingSize_solves.1

example : failureProbability (greedyMatchingSize.algorithm (Fin 4) (1/2)) []
    (IsMaximalMatchingSize (⊥ : SimpleGraph (Fin 4))) = 0 := by
  apply greedyMatchingSize_failure_eq_zero _ []
  constructor
  · exact List.nodup_nil
  · simp

-- With no edges, random order has a single possible listing, the empty stream.
example (ε : ℝ) : randomOrderFailure (greedyMatchingSize.algorithm (Fin 4) ε) ⊥
    (IsMaximalMatchingSize (⊥ : SimpleGraph (Fin 4))) = 0 := by
  classical
  have h : IsInsertionOnly (⊥ : SimpleGraph (Fin 4)) [] := ⟨List.nodup_nil, by simp⟩
  have hz := greedyMatchingSize_failure_eq_zero _ [] h
  have he : edgeEnumeration (⊥ : SimpleGraph (Fin 4)) = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [edgeEnumeration]
  simpa [randomOrderFailure, he, greedyMatchingSize] using hz

-- Execute the bounded machine on an actual edge, regardless of orientation or vertex labels.
open Cslib.Algorithms.Lean.TimeM in
example (e : Edge (Fin 4)) :
    (streamingImplementation (greedyMatchingSizeMachine (Fin 4)) 2).output (fun _ => 0)
      ((passInputs 1 [(e, true)]).mapIdx fun j a => (a, j)) = 1 := by
  classical
  have hn : e.val.out.1 ≠ e.val.out.2 := by
    intro h
    apply e.property
    rw [← e.val.mk_fst_out_snd_out]
    exact Sym2.mk_isDiag_iff.mpr h
  refine (greedyMatchingSizeMachine_output [e] 2 (fun _ => 0)).trans ?_
  norm_num [approxVertexCover, vertexCoverScan, hn]

#print axioms greedyMatchingSizeMachine
#print axioms greedyMatchingSizeMachine_output
#print axioms SolvesWithHighProbability
#print axioms IsMaximalMatchingSize
#print axioms greedyMatchingSize
#print axioms greedyMatchingSize_failure_eq_zero
#print axioms greedyMatchingSize_randomOrderFailure_eq_zero
#print axioms greedyMatchingSize_solves

#lint only unusedArguments in CSLibExt.Algorithms.Lean.Streaming.SemiStreamingGraph
