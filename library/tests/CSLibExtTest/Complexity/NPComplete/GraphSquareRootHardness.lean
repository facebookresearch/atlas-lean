/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphSquareRootHardness
import CSLibExt.Complexity.NPComplete.GraphSquareRoot.Internal.Construction

/-!
# Tests for the SAT reduction to GRAPH SQUARE ROOT

Checks:
- `satDec_polyManyOneRed_graphSquareRoot` has the expected `PolyManyOneRed` type.
- Any reduction witness accepts the encodings of the empty CNF and a single positive literal, and
  rejects the encoding of an unsatisfiable single empty clause as well as a malformed bitstring.
- `Internal.target` produces well-formed, feasible instances on the empty graph `(0, [])` and on
  the 3-colorable triangle `K₃`, and a well-formed, infeasible instance on `K₄`.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphSquareRootHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot
open MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot.Internal
open Cslib.CookLevin Cslib.Complexity.Karp

/-- The public reduction theorem has the expected type and is accessible without `WantedExt`. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec graphSquareRootDec :=
  satDec_polyManyOneRed_graphSquareRoot

private theorem satDec_empty_cnf : satDec (encodeCNF []) = true := by
  classical
  change (if encodeCNF [] ∈ SATLang then true else false) = true
  rw [ite_eq_left_iff]; intro h; exact (h ⟨[], rfl, fun _ => false, by simp⟩).elim

private theorem satDec_unit_pos : satDec (encodeCNF [[(0, true)]]) = true := by
  classical
  change (if encodeCNF [[(0, true)]] ∈ SATLang then true else false) = true
  rw [ite_eq_left_iff]; intro h; exact (h ⟨[[(0, true)]], rfl, fun _ => true, by simp⟩).elim

private theorem satDec_empty_clause : satDec (encodeCNF [[]]) = false := by
  classical
  change (if encodeCNF [[]] ∈ SATLang then true else false) = false
  rw [ite_eq_right_iff]; intro h; exfalso
  rcases h with ⟨φ, hφ, ρ, hsat⟩
  cases encodeCNF_injective hφ
  simp at hsat

private theorem satDec_malformed : satDec [true] = false := by
  classical
  change (if [true] ∈ SATLang then true else false) = false
  rw [ite_eq_right_iff]; intro h; exfalso
  rcases h with ⟨φ, hφ, _⟩
  have hdec := congrArg decodeCNF hφ
  rw [decodeCNF_encodeCNF] at hdec
  have hnone : decodeCNF [true] = none := rfl
  rw [hnone] at hdec
  cases hdec

/-- Any polynomial-time reduction witness from `satDec_polyManyOneRed_graphSquareRoot` maps
satisfiable CNFs (`[]`, `[[(0, true)]]`) to accepted instances and unsatisfiable or malformed
inputs (`[[]]`, `[true]`) to rejected instances. -/
example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
    graphSquareRootDec (f (encodeCNF [])) = true ∧
    graphSquareRootDec (f (encodeCNF [[(0, true)]])) = true ∧
    graphSquareRootDec (f (encodeCNF [[]])) = false ∧
    graphSquareRootDec (f [true]) = false := by
  obtain ⟨f, hpoly, hred⟩ := satDec_polyManyOneRed_graphSquareRoot
  refine ⟨f, hpoly, ?_, ?_, ?_, ?_⟩
  · rw [← hred]; exact satDec_empty_cnf
  · rw [← hred]; exact satDec_unit_pos
  · rw [← hred]; exact satDec_empty_clause
  · rw [← hred]; exact satDec_malformed

/-- On the empty graph `(0, [])`, `Internal.target` yields an 8-vertex, well-formed, feasible
instance accepted by `graphSquareRootDec`. -/
example : (target 0 []).1 = 8 ∧ WellFormed (target 0 []) ∧ GraphSquareRootFeasible (target 0 []) ∧
    graphSquareRootDec (bitEncode (target 0 [])) = true := by
  classical
  have hb : ∀ e ∈ ([] : List (ℕ × ℕ)), e.1 < 0 ∧ e.2 < 0 ∧ e.1 ≠ e.2 := by simp
  have hwf : WellFormed (target 0 []) := wellFormed_target hb
  have hcol : (edgeGraph 0 []).Colorable 3 := ⟨⟨fun v => Fin.elim0 v, fun {u} => Fin.elim0 u⟩⟩
  have hfeas : GraphSquareRootFeasible (target 0 []) := (feasible_target_iff hb).2 hcol
  refine ⟨rfl, hwf, hfeas, ?_⟩
  simp [graphSquareRootDec, bitDecode_bitEncode, hwf, hfeas]

/-- On the 3-colorable triangle `K₃`, `Internal.target` yields a well-formed, feasible instance. -/
example :
    let es := [(0, 1), (1, 2), (0, 2)]
    WellFormed (target 3 es) ∧ GraphSquareRootFeasible (target 3 es) := by
  intro es
  have hb : ∀ e ∈ es, e.1 < 3 ∧ e.2 < 3 ∧ e.1 ≠ e.2 := by decide
  refine ⟨wellFormed_target hb, (feasible_target_iff hb).2 ?_⟩
  refine ⟨⟨fun v => v, ?_⟩⟩
  intro u v huv
  exact (edgeGraph 3 es).ne_of_adj huv

/-- On the non-3-colorable graph `K₄`, `Internal.target` yields a well-formed, infeasible instance
rejected by `graphSquareRootDec`. -/
example :
    let es := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    WellFormed (target 4 es) ∧ ¬ GraphSquareRootFeasible (target 4 es) ∧
    graphSquareRootDec (bitEncode (target 4 es)) = false := by
  classical
  intro es
  have hb : ∀ e ∈ es, e.1 < 4 ∧ e.2 < 4 ∧ e.1 ≠ e.2 := by decide
  have hwf : WellFormed (target 4 es) := wellFormed_target hb
  have hnot : ¬ (edgeGraph 4 es).Colorable 3 := by
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by simp [edgeGraph, es])
    have h02 : c 0 ≠ c 2 := c.valid (by simp [edgeGraph, es])
    have h03 : c 0 ≠ c 3 := c.valid (by simp [edgeGraph, es])
    have h12 : c 1 ≠ c 2 := c.valid (by simp [edgeGraph, es])
    have h13 : c 1 ≠ c 3 := c.valid (by simp [edgeGraph, es])
    have h23 : c 2 ≠ c 3 := c.valid (by simp [edgeGraph, es])
    omega
  have hnfeas : ¬ GraphSquareRootFeasible (target 4 es) := by
    rw [feasible_target_iff hb]
    exact hnot
  refine ⟨hwf, hnfeas, ?_⟩
  simp [graphSquareRootDec, bitDecode_bitEncode, hnfeas]

end CSLibExtTest.Complexity.NPComplete.GraphSquareRootHardness
