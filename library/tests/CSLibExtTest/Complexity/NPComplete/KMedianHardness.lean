/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KMedianHardness
import CSLibExt.Complexity.NPComplete.KMedianMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # SAT reduces to k-MEDIAN: preserved answers and NP-completeness -/

namespace CSLibExtTest.Complexity.NPComplete.KMedianHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.KMedian

-- One map sends the empty formula, which every assignment satisfies, to a yes-instance, and the
-- formula with one empty clause, which no assignment satisfies, to a no-instance; the empty bit
-- string, which encodes no formula, also goes to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    kMedianDec (f (encodeCNF [])) = true ∧
    kMedianDec (f (encodeCNF [[]])) = false ∧
    kMedianDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_kMedian
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    simp only [satDec, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
    exact ⟨[], rfl, fun _ => false, by simp⟩
  · rw [← h]
    simp only [satDec, ite_eq_right_iff, Bool.true_eq_false, imp_false]
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] (by simp)
  · rw [← h]
    simp only [satDec, ite_eq_right_iff, Bool.true_eq_false, imp_false]
    rintro ⟨φ, he, -⟩
    simp [encodeCNF] at he

-- k-MEDIAN is NP-hard, and with its membership in NP, NP-complete.
example : NPHard kMedianDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_kMedian

example : NPComplete kMedianDec :=
  NPComplete.mk kMedian_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_kMedian)

end CSLibExtTest.Complexity.NPComplete.KMedianHardness
