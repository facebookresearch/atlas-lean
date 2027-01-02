/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RayIntersectionCliqueComplete
import CSLibExt.Complexity.NPComplete.RayIntersectionClique.LineTests
import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Emit

/-!
# Tests for clique in open ray intersection graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.RayIntersectionCliqueComplete

open MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique

example : rayIntersectionCliqueDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
    ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ MetaMathlibExt.ComplexityTheory.NP →
        Cslib.CookLevin.PolyManyOneRed L rayIntersectionCliqueDec :=
  rayIntersectionClique_npComplete

private def east : Ray := (((0, 0), (0, 0)), ((1, 0), (0, 0)))

-- Equality is geometric, even with different encodings and direction magnitudes.
example : Test.same east (((3, 3), (1, 1)), ((5, 2), (4, 4))) = true := by decide
example : Test.proper (((0, 0), (0, 0)), ((1, 1), (2, 2))) = false := by decide

-- A shared excluded origin, opposite overlapping rays, and disjoint parallel lines.
example : Test.meets east (((0, 0), (0, 0)), ((0, 1), (0, 0))) = false := by decide
example : Test.meets east (((2, 0), (0, 0)), ((0, 1), (0, 0))) = true := by decide
example : Test.meets east (((0, 0), (1, 0)), ((1, 0), (0, 0))) = false := by decide

-- A transversal through the endpoint fails, but crosses one step to the right.
example : Test.meets east (((0, 0), (0, 1)), ((0, 0), (1, 0))) = false := by decide
example : Test.meets east (((1, 0), (0, 1)), ((0, 0), (1, 0))) = true := by decide

-- Nested lower chords 0–3 and 1–2. The inner source misses only its own destination.
example : Test.meets (Dual.emit 4 ⟨.a, 1, 2⟩) (Dual.emit 4 ⟨.b, 2, 1⟩) = false ∧
    Test.meets (Dual.emit 4 ⟨.a, 1, 2⟩) (Dual.emit 4 ⟨.b, 3, 0⟩) = true := by decide +kernel

-- The same nesting on the upper page uses the other varying cutoff.
example : Test.meets (Dual.emit 4 ⟨.z, 1, 2⟩) (Dual.emit 4 ⟨.t, 2, 1⟩) = false ∧
    Test.meets (Dual.emit 4 ⟨.z, 1, 2⟩) (Dual.emit 4 ⟨.t, 3, 0⟩) = true := by decide +kernel

-- The empty formula is satisfiable, whereas a single empty clause is not.
example : rayIntersectionCliqueDec (Build.reduce []) = true := by
  classical
  rw [← Build.reduce_correct, Cslib.Complexity.DenseSAT.denseSatDec, decide_eq_true_eq]
  exact ⟨[], by simp [Cslib.Complexity.DenseSAT.cnfSat, Cslib.Complexity.DenseSAT.decodeCNF,
    Cslib.Complexity.DenseSAT.decodeAux]⟩

example : rayIntersectionCliqueDec (Build.reduce [false, false]) = false := by
  classical
  rw [← Build.reduce_correct, Cslib.Complexity.DenseSAT.denseSatDec, decide_eq_false_iff_not]
  rintro ⟨a, ha⟩
  exact Cslib.Complexity.DenseSAT.clauseSat_nil a (ha [] (by decide))

end CSLibExtTest.Complexity.NPComplete.RayIntersectionCliqueComplete
