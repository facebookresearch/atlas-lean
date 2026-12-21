/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CoupledTaskSchedulingHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.CoupledTaskScheduling

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The same polynomial-time map must work for a unit clause, two opposing unit clauses,
-- and an unfinished unary clause count.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    coupledTaskSchedulingDec (f (encodeCNF [[(0, true)]])) = true ∧
    coupledTaskSchedulingDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    coupledTaskSchedulingDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_coupledTaskScheduling
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp := hv [(0, true)] (by simp)
    have hn := hv [(0, false)] (by simp)
    simp at hp hn
    exact Bool.false_ne_true (hn.symm.trans hp)
  · rw [← h]
    have bad : [true] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he, show decodeCNF [true] = none from rfl] at hd
      contradiction
    simp [satDec, bad]

end MetaMathlibExt.Complexity.NPComplete.CoupledTaskScheduling
