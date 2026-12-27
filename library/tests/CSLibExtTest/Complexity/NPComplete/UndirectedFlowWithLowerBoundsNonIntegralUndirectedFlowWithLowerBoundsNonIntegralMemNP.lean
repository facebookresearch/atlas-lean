/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegralUndirectedFlowWithLowerBoundsNonIntegralMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for UNDIRECTED FLOW WITH LOWER BOUNDS with non-integral flows in NP

The membership theorem is unpacked into a verifier. The verifier is then applied to a yes-instance
whose witness flow is not integral and to a malformed no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegralMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBounds
open MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegral

example : nonIntegralDec ∈ Cslib.Complexity.NP :=
  undirectedFlowWithLowerBoundsNonIntegral_mem_NP

/-- The membership theorem, unpacked: a polynomial-time verifier with polynomially bounded
certificates. -/
theorem exists_verifier : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      ∀ x, nonIntegralDec x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true :=
  undirectedFlowWithLowerBoundsNonIntegral_mem_NP

/-- The path `0 - 1 - 2` with lower bounds `1` and `2`, capacities `3` and `4`, source `0`, sink
`2` and requirement `2`. -/
private abbrev path : UndirectedFlowWithLowerBoundsInstance :=
  (3, [(0, 1, 1, 3), (1, 2, 2, 4)], 0, 2, 2)

private theorem sum_three (g : Fin path.1 → ℝ) :
    ∑ x, g x = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ :=
  Fin.sum_univ_three g

/-- The path is a yes-instance, witnessed by the non-integral flow `5 / 2` along both edges. -/
theorem path_feasible : NonIntegralFeasible path := by
  refine ⟨by decide, by decide,
    fun u v => if (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) then 5 / 2 else 0,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u v
    beta_reduce
    split_ifs <;> norm_num
  · intro u v
    fin_cases u <;> fin_cases v <;> norm_num [capacity, edgeRecord]
  · intro v hs ht
    fin_cases v <;> simp_all [Fin.sum_univ_three]
  · intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, endpoints, lowerBound, edgeRecord] <;>
      norm_num
  · rw [sum_three, sum_three]
    norm_num

theorem path_accepted : nonIntegralDec (bitEncode path) = true := by
  simp only [nonIntegralDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed endpoints; decide, path_feasible⟩

/-- Any verifier for the problem accepts a short certificate for the path. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧ R (bitEncode path, w) = true := by
  obtain ⟨p, R, hR, h⟩ := exists_verifier
  exact ⟨p, R, hR, (h _).mp path_accepted⟩

/-- The same path with requirement `0` is malformed, so it is a no-instance. -/
private abbrev zeroRequirement : UndirectedFlowWithLowerBoundsInstance :=
  (3, [(0, 1, 1, 3), (1, 2, 2, 4)], 0, 2, 0)

theorem zeroRequirement_rejected : nonIntegralDec (bitEncode zeroRequirement) = false := by
  simp only [nonIntegralDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  intro hw
  exact absurd hw.2.2.2.2 (lt_irrefl 0)

/-- No verifier for the problem accepts any short certificate for the malformed instance. -/
example (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (h : ∀ x, nonIntegralDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    (w : List Bool) (hw : w.length ≤ p.eval (bitEncode zeroRequirement).length) :
    R (bitEncode zeroRequirement, w) = false := by
  rw [Bool.eq_false_iff]
  intro hR
  have := (h _).mpr ⟨w, hw, hR⟩
  rw [zeroRequirement_rejected] at this
  exact Bool.false_ne_true this

end CSLibExtTest.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegralMemNP
