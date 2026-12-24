/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardinessSatDecPolyManyOneRedTwoMachineUnitNoWaitJobShopWeightedTardiness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to weighted tardiness

One polynomial-time map accepts a satisfiable implication with a required antecedent and
rejects both its inconsistent extension and a malformed SAT encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness

private def consistent : CNF := [[(0, true)], [(0, false), (1, true)]]

private def inconsistent : CNF := consistent ++ [[(1, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoMachineUnitNoWaitJobShopWeightedTardinessDec (f (encodeCNF consistent)) = true ∧
    twoMachineUnitNoWaitJobShopWeightedTardinessDec (f (encodeCNF inconsistent)) = false ∧
    twoMachineUnitNoWaitJobShopWeightedTardinessDec (f [true]) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_twoMachineUnitNoWaitJobShopWeightedTardiness
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp [consistent] at hc
    rcases hc with rfl | rfl <;> simp
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₁ := hv [(0, true)] (by simp [inconsistent, consistent])
    have h₂ := hv [(0, false), (1, true)] (by simp [inconsistent, consistent])
    have h₃ := hv [(1, false)] (by simp [inconsistent, consistent])
    simp at h₁ h₂ h₃
    obtain ⟨x, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := h₂ <;> simp_all
  · rw [← h]
    have bad : [true] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      change none = some φ at hd
      contradiction
    simp [satDec, bad]

end CSLibExtTest.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness
