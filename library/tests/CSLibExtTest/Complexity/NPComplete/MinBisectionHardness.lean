/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinBisectionHardness
import CSLibExt.Complexity.NPComplete.MinBisection.Internal.Correct
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Tactic.FinCases

/-!
# Tests for SAT reducing to MINIMUM BISECTION

Checks the stated reduction theorem on a satisfiable formula, an unsatisfiable formula, an empty
formula, and malformed inputs, and exercises the internal CLIQUE-to-MINIMUM-BISECTION map on
degenerate inputs (empty string, malformed header, wrong pair-bit count, `k > n`, `n = 0` with
`k = 0`, and small yes/no clique graphs).
-/

namespace CSLibExtTest.Complexity.NPComplete.MinBisectionHardness

open Cslib.CookLevin Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.MinBisection
open Cslib.Complexity.MinBisection.Internal.Correct

example : Cslib.Complexity.PolyManyOneRed satDec minBisectionDec :=
  satDec_polyManyOneRed_minBisection

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      minBisectionDec (f (encodeCNF [])) = true ∧
      minBisectionDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
      minBisectionDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      minBisectionDec (f []) = false ∧
      minBisectionDec (f [true]) = false := by
  obtain ⟨f, hf, hdec⟩ := satDec_polyManyOneRed_minBisection
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hdec]
    exact (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · rw [← hdec]
    exact (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [← hdec, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp h
    have h0 : v 0 = true := by simpa using hv [(0, true)] (by simp)
    have h1 : v 0 = false := by simpa using hv [(0, false)] (by simp)
    rw [h0] at h1
    exact Bool.noConfusion h1
  · rw [← hdec]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)
  · rw [← hdec]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

-- Degenerate and boundary inputs to `cliqueToMinBisection`.
example : cliqueToMinBisection [] = [] := rfl
example : cliqueToMinBisection [true] = [] := rfl
example : cliqueToMinBisection (encodeKG 0 2 []) = [] := by decide
example : cliqueToMinBisection (encodeKG 3 2 [true]) = [] := by decide
example : minBisectionDec (cliqueToMinBisection []) = false := rfl
example : minBisectionDec (cliqueToMinBisection (encodeKG 3 2 [true])) = false := by
  rw [← cliqueDec_eq_minBisectionDec, Bool.eq_false_iff]
  intro h
  obtain ⟨-, s, hs⟩ := kgDec_encodeKG_eq_true.mp h
  have hle : s.card ≤ 2 := by simpa using Finset.card_le_univ s
  have := hs.card_eq
  omega

-- `n = 0, k = 0` is a yes-instance (empty clique of size 0).
example : minBisectionDec (cliqueToMinBisection (encodeKG 0 0 [])) = true := by
  rw [← cliqueDec_eq_minBisectionDec]
  exact kgDec_encodeKG_eq_true.mpr ⟨rfl, ∅, by simp⟩

-- `K_2` has a 2-clique; the empty graph on 2 vertices does not.
example : minBisectionDec (cliqueToMinBisection (encodeKG 2 2 [true])) = true := by
  rw [← cliqueDec_eq_minBisectionDec]
  refine kgDec_encodeKG_eq_true.mpr ⟨rfl, Finset.univ, ?_⟩
  rw [SimpleGraph.isNClique_iff]
  refine ⟨fun a _ b _ hab => ⟨hab, ?_⟩, by simp⟩
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

example : minBisectionDec (cliqueToMinBisection (encodeKG 2 2 [false])) = false := by
  rw [← cliqueDec_eq_minBisectionDec, Bool.eq_false_iff]
  intro h
  obtain ⟨-, s, hs⟩ := kgDec_encodeKG_eq_true.mp h
  have hsub : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs.card_eq)
  have hadj := hs.isClique (hsub ▸ Finset.mem_univ (0 : Fin 2))
    (hsub ▸ Finset.mem_univ (1 : Fin 2)) (by decide)
  exact Bool.false_ne_true hadj.2

end CSLibExtTest.Complexity.NPComplete.MinBisectionHardness
