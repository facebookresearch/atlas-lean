/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinTwoSatHardness
import CSLibExt.Complexity.NPComplete.MinTwoSatMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# MINIMUM 2-SATISFIABILITY hardness tests

The tests check `satDec_polyManyOneRed_minTwoSat` on five boundary inputs using one shared
polynomial-time map: the empty CNF formula (accepted), the formula with one empty clause
(rejected), a satisfiable two-clause formula `x₀ ∧ ¬x₁` (accepted), an unsatisfiable formula
`x₀ ∧ ¬x₀` (rejected), and every undecodable bitstring, including `[]` (rejected). A final test
combines `satDec_polyManyOneRed_minTwoSat` with `minTwoSat_mem_NP` and the Cook-Levin theorem
to derive `Cslib.Complexity.NPComplete minTwoSatDec`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinTwoSatHardness

open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MinTwoSat

-- Boundary cases on a single polynomial-time reduction map.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    minTwoSatDec (f (encodeCNF [])) = true ∧
    minTwoSatDec (f (encodeCNF [[]])) = false ∧
    minTwoSatDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    minTwoSatDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    minTwoSatDec (f []) = false ∧
    ∀ x, decodeCNF x = none → minTwoSatDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minTwoSat
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_, fun x hx =>
    (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun x => decide (x = 0), fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, by decide⟩
    · exact ⟨1, false, by simp, by decide⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x1, b1, hm1, h1⟩ := hv [(0, true)] (by simp)
    obtain ⟨x2, b2, hm2, h2⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm1 hm2
    rcases hm1 with ⟨rfl, rfl⟩
    rcases hm2 with ⟨rfl, rfl⟩
    simp [h1] at h2
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

-- Combining the reduction with Cook-Levin and NP membership yields NP-completeness.
example : NPComplete minTwoSatDec :=
  NPComplete.mk minTwoSat_mem_NP
    (NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minTwoSat)

end CSLibExtTest.Complexity.NPComplete.MinTwoSatHardness
