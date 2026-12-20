/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O3UnitChainsTotalTardinessMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! # Certificates for a chain in reverse index order and a repeated precedence arc -/

namespace CSLibExtTest.Complexity.NPComplete.O3UnitChainsTotalTardinessMemNP

open MetaMathlibExt BitstringEncoding Complexity.NPComplete
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance)
open O3UnitChainsTotalTardiness

private def chain : F3UnitChainsLateJobsInstance := ([5, 2], [(1, 0)], 2)
private def repeated : F3UnitChainsLateJobsInstance := ([5, 2], [(1, 0), (1, 0)], 2)

-- Job 1 completes at 3, then job 0 at 6. Each uses one unit of the budget.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode chain).length ∧ R (bitEncode chain, w)) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length ∧
      R (bitEncode repeated, w) := by
  obtain ⟨p, R, hR, h⟩ := o3UnitChainsTotalTardiness_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, mt (h _).mpr ?_⟩
  · simp only [o3UnitChainsTotalTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨⟨by decide, by decide, by decide, by decide, ?_⟩,
      ![![3, 0], ![4, 1], ![5, 2]], ?_, by decide⟩
    · intro i cycle
      obtain ⟨a, first, _⟩ := Relation.TransGen.head'_iff.mp cycle
      obtain ⟨b, _, last⟩ := Relation.TransGen.tail'_iff.mp cycle
      simp only [chain, List.mem_singleton, Prod.mk.injEq] at first last
      omega
    · unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
        UnitFlowShopPrecedenceMakespan.Prec
      decide
  · simp only [o3UnitChainsTotalTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact fun h => (by decide : ¬ repeated.2.1.Nodup) h.1.1

end CSLibExtTest.Complexity.NPComplete.O3UnitChainsTotalTardinessMemNP
