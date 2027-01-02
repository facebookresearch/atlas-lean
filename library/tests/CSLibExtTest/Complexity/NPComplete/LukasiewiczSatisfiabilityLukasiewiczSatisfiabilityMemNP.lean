/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LukasiewiczSatisfiabilityLukasiewiczSatisfiabilityMemNP
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certificates for Łukasiewicz logic satisfiability

The examples exercise a formula satisfiable at a fractional value, an unsatisfiable formula,
and instances rejected during parsing or decoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.LukasiewiczSatisfiabilityLukasiewiczSatisfiabilityMemNP

open MetaMathlibExt.Complexity.NPComplete.LukasiewiczSatisfiability
open MetaMathlibExt.BitstringEncoding

private def fractional : List ℕ := [8, 8, 0, 3, 8, 0, 8, 3, 4]
private def impossible : List ℕ := [8, 8, 0, 2]

private theorem fractional_yes : lukasiewiczSatisfiabilityDec (bitEncode fractional) = true := by
  classical
  simp only [lukasiewiczSatisfiabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, ?_⟩
  refine ⟨.wedge (.imp (.var 0) (.neg (.var 0))) (.imp (.neg (.var 0)) (.var 0)), rfl,
    fun _ => 1 / 2, ?_, ?_⟩
  · intro k
    norm_num [Set.mem_Icc]
  · norm_num [eval]

private theorem impossible_no : lukasiewiczSatisfiabilityDec (bitEncode impossible) = false := by
  classical
  simp only [lukasiewiczSatisfiabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, t, hp, σ, _, hv⟩
  have ht : t = .otimes (.var 0) (.neg (.var 0)) := Option.some.inj hp.symm
  subst t
  have h : σ 0 + (1 - σ 0) - 1 = 0 := by ring
  norm_num [eval, h] at hv

example : lukasiewiczSatisfiabilityDec (bitEncode ([8, 3] : List ℕ)) = false := by
  classical
  simp only [lukasiewiczSatisfiabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => (by unfold WellFormed; decide : ¬ WellFormed ([8, 3] : List ℕ)) h.1

example : lukasiewiczSatisfiabilityDec [true] = false := by
  have h : bitDecode (α := List ℕ) [true] = none := rfl
  simp [lukasiewiczSatisfiabilityDec, h]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode fractional).length ∧
      R (bitEncode fractional, w) = true) ∧
    ¬ (∃ w : List Bool, w.length ≤ p.eval (bitEncode impossible).length ∧
      R (bitEncode impossible, w) = true) := by
  obtain ⟨p, R, hR, h⟩ := lukasiewiczSatisfiability_mem_NP
  refine ⟨p, R, hR, (h _).mp fractional_yes, fun hn => ?_⟩
  have hy := (h _).mpr hn
  simp [impossible_no] at hy

end CSLibExtTest.Complexity.NPComplete.LukasiewiczSatisfiabilityLukasiewiczSatisfiabilityMemNP
