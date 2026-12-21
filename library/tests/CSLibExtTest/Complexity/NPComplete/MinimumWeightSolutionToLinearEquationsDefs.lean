/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquationsDefs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MinimumWeightSolutionToLinearEquationsInstance) :
    minimumWeightSolutionToLinearEquationsDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumWeightSolutionToLinearEquationsFeasible i := by
  simp [minimumWeightSolutionToLinearEquationsDec, bitDecode_bitEncode]

/-- One variable and the equations `y = bₖ`, with the bound `1`. -/
private abbrev eqs (bs : List ℕ) : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, bs.map fun b => ([(1, 0)], (b, 0)), 1)

/-- `y = 2` solves `y = 2` with one nonzero entry. -/
private theorem two_feasible : MinimumWeightSolutionToLinearEquationsFeasible (eqs [2]) := by
  refine ⟨fun _ => 2, by decide, fun e he => ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
  subst he
  simp [intOf]

/-- `y = 1` and `y = 2` have no common solution. -/
private theorem inconsistent : ¬ MinimumWeightSolutionToLinearEquationsFeasible (eqs [1, 2]) := by
  rintro ⟨y, -, he⟩
  have h1 := he _ (List.mem_cons_self ..)
  have h2 := he _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  simp [intOf] at h1 h2
  rw [h1] at h2
  norm_num at h2

/-- `y₀ = 1` and `y₁ = 1` with at most one nonzero entry. -/
private abbrev both : MinimumWeightSolutionToLinearEquationsInstance :=
  (2, [([(1, 0), (0, 0)], (1, 0)), ([(0, 0), (1, 0)], (1, 0))], 1)

/-- The solution `y = (1, 1)` is unique and has two nonzero entries. -/
private theorem both_infeasible : ¬ MinimumWeightSolutionToLinearEquationsFeasible both := by
  rintro ⟨y, hc, he⟩
  have h1 := he _ (List.mem_cons_self ..)
  have h2 := he _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  change ∑ j : Fin 2, (intOf (([(1, 0), (0, 0)] : List (ℕ × ℕ)).getD j (0, 0)) : ℚ) * y j =
    intOf (1, 0) at h1
  change ∑ j : Fin 2, (intOf (([(0, 0), (1, 0)] : List (ℕ × ℕ)).getD j (0, 0)) : ℚ) * y j =
    intOf (1, 0) at h2
  simp [Fin.sum_univ_two, intOf] at h1 h2
  have hall : (Finset.univ.filter fun j => y j ≠ 0) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => by
      have hj : ∀ j : Fin both.1, j = 0 ∨ j = 1 := by decide
      rcases hj j with rfl | rfl
      · exact h1 ▸ one_ne_zero
      · exact h2 ▸ one_ne_zero
  rw [hall] at hc
  exact absurd hc (by decide)

/-- The decision problem accepts the encoding of `eqs [2]`. -/
example : minimumWeightSolutionToLinearEquationsDec (bitEncode (eqs [2])) = true := by
  have hw : WellFormed (eqs [2]) := by unfold WellFormed; decide
  simp [minimumWeightSolutionToLinearEquationsDec, bitDecode_bitEncode, hw, two_feasible]

/-- It rejects the encoding of the well-formed, inconsistent instance `eqs [1, 2]`. -/
example : WellFormed (eqs [1, 2]) ∧
    minimumWeightSolutionToLinearEquationsDec (bitEncode (eqs [1, 2])) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [minimumWeightSolutionToLinearEquationsDec, bitDecode_bitEncode, inconsistent]

/-- It rejects the encoding of the well-formed instance `both`, whose only solution is too
heavy. -/
example : WellFormed both ∧
    minimumWeightSolutionToLinearEquationsDec (bitEncode both) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [minimumWeightSolutionToLinearEquationsDec, bitDecode_bitEncode, both_infeasible]

/-- Convention: `intOf (p, q) = p - q`. -/
example : intOf (2, 5) = -3 := by decide

/-- Malformed: a tuple of length `2` with `m = 1`. The feasibility predicate reads only the first
entry and accepts the instance. -/
example : MinimumWeightSolutionToLinearEquationsFeasible (1, [([(1, 0), (5, 0)], (2, 0))], 1) ∧
    ¬ WellFormed ((1, [([(1, 0), (5, 0)], (2, 0))], 1) :
      MinimumWeightSolutionToLinearEquationsInstance) := by
  refine ⟨⟨fun _ => 2, by decide, fun e he => ?_⟩, by unfold WellFormed; decide⟩
  simp only [List.mem_singleton] at he
  subst he
  simp [intOf]

/-- Malformed: `K = 2` exceeds `m = 1`. -/
example : ¬ WellFormed ((1, [], 2) : MinimumWeightSolutionToLinearEquationsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumWeightSolutionToLinearEquationsDec [true] = false := by
  have h : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) [true] = none := rfl
  simp [minimumWeightSolutionToLinearEquationsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
