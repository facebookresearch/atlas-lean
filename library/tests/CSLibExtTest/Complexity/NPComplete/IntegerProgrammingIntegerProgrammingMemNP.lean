/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntegerProgrammingIntegerProgrammingMemNP
import Mathlib.Tactic.NormNum

/-!
# Verifier certificates for one-variable integer programs
-/

namespace CSLibExtTest.Complexity.NPComplete.IntegerProgrammingIntegerProgrammingMemNP

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntegerProgramming

-- The constraint forces y ≤ -2. The objective -y ≥ 2 is met at equality.
private def feasible : IntegerProgrammingInstance :=
  (1, [([(1, 0)], (0, 2))], [(0, 1)], (2, 0))

private theorem accepts : integerProgrammingDec (bitEncode feasible) = true := by
  classical
  simp only [integerProgrammingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, feasible], [-2], rfl, ?_, ?_⟩ <;>
    norm_num [feasible, dot, toInt]

-- Raising the lower bound on y to -1 contradicts the same constraint.
private def infeasible : IntegerProgrammingInstance :=
  (1, [([(1, 0)], (0, 2))], [(1, 0)], (0, 1))

private theorem rejects : integerProgrammingDec (bitEncode infeasible) = false := by
  classical
  simp only [integerProgrammingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, y, hlen, hrow, hobj⟩
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (show y.length = 1 from hlen)
  have h := hrow ([(1, 0)], (0, 2)) (by simp [infeasible])
  norm_num [infeasible, dot, toInt] at h hobj
  omega

-- One verifier accepts a short certificate for the first instance and rejects every
-- certificate within its length bound for the second.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode feasible).length ∧ R (bitEncode feasible, w)) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode infeasible).length →
        R (bitEncode infeasible, w) = false := by
  obtain ⟨p, R, hp, spec⟩ := integerProgramming_mem_NP
  refine ⟨p, R, hp, (spec _).mp accepts, fun w hw => ?_⟩
  cases he : R (bitEncode infeasible, w) with
  | false => rfl
  | true => exact Bool.noConfusion (rejects.symm.trans ((spec _).mpr ⟨w, hw, he⟩))

end CSLibExtTest.Complexity.NPComplete.IntegerProgrammingIntegerProgrammingMemNP
