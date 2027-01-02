/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DefectiveSuperconcentratorHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the SAT reduction to DEFECTIVE SUPERCONCENTRATOR

Tests covered in this file (the NP-hardness transfer and existential witness-map pattern follows
`CSLibExtTest.Complexity.NPComplete.MaximumEdgeBicliqueHardness`):
- Transfer of `NPHard` from `satDec` to `defectiveSuperconcentratorDec`.
- A single polynomial-time witness map preserving answers across degenerate and nontrivial inputs:
  empty formula (`k = 0`), negative unit clause (`k = 1`, `n = 1`), empty clause (`k = 1`, `n = 0`),
  satisfiable two-clause equivalence (`k = 2`, `n = 4`), unsatisfiable three-clause formula
  (`k = 3`, `n = 3`), formula with an empty clause among two clauses (`k = 2`, `n = 1`), and
  malformed bitstring `[true]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.DefectiveSuperconcentratorHardness

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.DefectiveSuperconcentrator

-- Transfer NP-hardness from SAT to DEFECTIVE SUPERCONCENTRATOR.
example : NPHard defectiveSuperconcentratorDec :=
  NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_defectiveSuperconcentrator

-- Check all branches of the reduction on concrete CNF formulas and a malformed bitstring.
example :
    ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
      defectiveSuperconcentratorDec (reduce (encodeCNF [])) = true ∧
      defectiveSuperconcentratorDec (reduce (encodeCNF [[(0, false)]])) = true ∧
      defectiveSuperconcentratorDec (reduce (encodeCNF [[]])) = false ∧
      defectiveSuperconcentratorDec
        (reduce (encodeCNF [[(0, true), (1, false)], [(0, false), (1, true)]])) = true ∧
      defectiveSuperconcentratorDec
        (reduce (encodeCNF [[(0, true)], [(0, false)], [(1, true)]])) = false ∧
      defectiveSuperconcentratorDec (reduce (encodeCNF [[], [(0, true)]])) = false ∧
      defectiveSuperconcentratorDec (reduce [true]) = false := by
  rcases satDec_polyManyOneRed_defectiveSuperconcentrator with ⟨reduce, hpoly, hpres⟩
  have ofSat : ∀ φ : CNF, CNFSat φ → defectiveSuperconcentratorDec (reduce (encodeCNF φ)) = true :=
    fun φ hφ => (hpres (encodeCNF φ)).symm.trans ((satDec_encodeCNF φ).mpr hφ)
  have ofUnsat : ∀ φ : CNF, ¬ CNFSat φ →
      defectiveSuperconcentratorDec (reduce (encodeCNF φ)) = false := by
    intro φ hφ
    rw [← hpres, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    exact hφ
  refine ⟨reduce, hpoly,
    ofSat [] ⟨fun _ => true, by simp⟩,
    ofSat [[(0, false)]] ⟨fun _ => false, by simp⟩,
    ofUnsat [[]] (by simp [CNFSat]),
    ofSat [[(0, true), (1, false)], [(0, false), (1, true)]] ⟨fun _ => true, by simp⟩,
    ofUnsat [[(0, true)], [(0, false)], [(1, true)]] (by
      rintro ⟨v, hv⟩
      have h1 : v 0 = true := by simpa using hv [(0, true)] (by simp)
      have h2 : v 0 = false := by simpa using hv [(0, false)] (by simp)
      exact Bool.false_ne_true (h2.symm.trans h1)),
    ofUnsat [[], [(0, true)]] (by
      rintro ⟨v, hv⟩
      simpa using hv [] (by simp)),
    (hpres [true]).symm.trans (satDec_of_decodeCNF_eq_none rfl)⟩

end CSLibExtTest.Complexity.NPComplete.DefectiveSuperconcentratorHardness
