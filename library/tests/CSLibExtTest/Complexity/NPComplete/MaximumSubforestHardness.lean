/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumSubforestHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to MAXIMUM SUBFOREST -/

namespace CSLibExtTest.Complexity.NPComplete.MaximumSubforestHardness

open MetaMathlibExt.Complexity.NPComplete.MaximumSubforest
open Cslib.Complexity.Karp Cslib.CookLevin
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

-- One map must work on a satisfiable formula, an empty clause and every failed decode.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maximumSubforestDec (f (encodeCNF [])) = true ∧
    maximumSubforestDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → maximumSubforestDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maximumSubforest
  refine ⟨f, hf, ?_, ?_, fun x hx => ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · refine Bool.eq_false_iff.mpr fun hs => ?_
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    simpa using hv [] (by simp)
  · have hn : x ∉ SATLang := by
      rintro ⟨φ, rfl, -⟩
      rw [decodeCNF_encodeCNF] at hx
      contradiction
    simp [satDec, hn]

-- The dummy block leaves a positive threshold on the empty source graph.
example : WellFormed (instanceOf 0 [] 0) ∧ MaximumSubforestFeasible (instanceOf 0 [] 0) := by
  refine ⟨well_formed.mpr le_rfl, host 0, .refl _, ?_, ?_⟩
  · simp [instanceOf, host, layout_length]
  · simp [instanceOf]

example : ¬ WellFormed (instanceOf 0 [] 1) := by simp [well_formed]

-- The single edge of a two-vertex source requires a deletion, and one is enough.
example : ¬ MaximumSubforestFeasible (instanceOf 2 (edgesOfBits 2 [true]) 0) ∧
    MaximumSubforestFeasible (instanceOf 2 (edgesOfBits 2 [true]) 1) := by
  have hb : [true].length = (pairs 2).length := by decide
  constructor
  · intro h
    obtain ⟨C, hc, hcov⟩ := cover_of_feasible hb (by decide) h
    have adj : (toGraph 2 [true]).Adj 0 1 := ⟨by decide, by decide⟩
    simpa [Finset.card_eq_zero.mp hc] using hcov adj
  · refine feasible_of_cover hb {0} (by simp) ?_
    intro a b hab
    have hne : a.val ≠ b.val := fun he => hab.1 (Fin.ext he)
    have : a.val = 0 ∨ b.val = 0 := by omega
    rcases this with ha | hb
    · exact Or.inl (Finset.mem_singleton.mpr (Fin.ext ha))
    · exact Or.inr (Finset.mem_singleton.mpr (Fin.ext hb))

end CSLibExtTest.Complexity.NPComplete.MaximumSubforestHardness
