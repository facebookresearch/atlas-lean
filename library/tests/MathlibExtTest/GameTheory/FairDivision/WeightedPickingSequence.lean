/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.GameTheory.FairDivision.WeightedPickingSequence
import MathlibExt.GameTheory.FairDivision.WeightedNashWelfare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the weighted picking sequence and maximum weighted Nash welfare allocations

Two agents with weights `1` and `2` pick three goods, which agent `0` values at `3`, `2`, `1` and
agent `1` at `1`, `3`, `2`. The run in which agent `0` picks good `0` and agent `1` picks goods `1`
and `2` is a weighted picking sequence; a run in which agent `0` picks at the first two steps is
not. With one agent who values the only good at `1`, the set of that agent is a largest set of
agents with bundles of positive value, the empty set is not, and the only allocation is a maximum
weighted Nash welfare allocation. -/

namespace MathlibExtTest.GameTheory.FairDivision.WeightedPickingSequence

open MathlibExt.GameTheory.FairDivision.Indivisible

-- Agent 0 values the goods at 3, 2, 1, and agent 1 at 1, 3, 2; the weights are 1 and 2.
private def v : Fin 2 → Fin 3 → ℝ := ![![3, 2, 1], ![1, 3, 2]]
private def w : Fin 2 → ℝ := ![1, 2]
private def who : Fin 3 → Fin 2 := ![0, 1, 1]

-- Agent `i` has picked `![![0, 1, 1], ![0, 0, 1]] i t` goods before step `t`.
private theorem prefixCount_who (i : Fin 2) (t : Fin 3) :
    PickingSequence.prefixCount who t i = ![![0, 1, 1], ![0, 0, 1]] i t := by
  revert i t
  decide

/-- Agent `0` picking good `0` and agent `1` picking goods `1` and `2` is a weighted picking
sequence for the weights `1` and `2`. -/
example : IsWeightedPickingSequence v w (Equiv.refl (Fin 3)) who := by
  refine ⟨fun t j => ?_, fun t u htu => ?_⟩
  · simp only [prefixCount_who]
    fin_cases t <;> fin_cases j <;> norm_num [who, w]
  · fin_cases t <;> fin_cases u <;> norm_num [who, v] at *

/-- Agent `0` picking at the first two steps is not a weighted picking sequence for the weights
`1` and `2`. -/
example : ¬ IsWeightedPickingSequence v w (Equiv.refl (Fin 3)) ![0, 0, 1] := by
  rintro ⟨h, -⟩
  have e0 : PickingSequence.prefixCount (![0, 0, 1] : Fin 3 → Fin 2) ((1 : Fin 3) : ℕ)
      ((![0, 0, 1] : Fin 3 → Fin 2) 1) = 1 := by
    decide
  have e1 : PickingSequence.prefixCount (![0, 0, 1] : Fin 3 → Fin 2) ((1 : Fin 3) : ℕ) 1 = 0 := by
    decide
  have h1 := h 1 1
  rw [e0, e1] at h1
  norm_num [w] at h1

/-- The allocation of the run gives good `0` to agent `0` and good `2` to agent `1`. -/
example : pickingAllocation (Equiv.refl (Fin 3)) who 0 = 0 ∧
    pickingAllocation (Equiv.refl (Fin 3)) who 2 = 1 := by
  decide

-- One agent values the only good at 1.
private def u : Fin 1 → Fin 1 → ℝ := fun _ _ => 1

private theorem value_u (A : Fin 1 → Fin 1) : value u A 0 = 1 := by
  have hA : A = fun _ => 0 := Subsingleton.elim _ _
  subst hA
  simp [value, bundle, bundleValue, u]

private theorem isLargestPositiveSet_u : IsLargestPositiveSet u {0} := by
  unfold IsLargestPositiveSet IsSimultaneouslyPositive
  refine ⟨⟨fun _ => 0, fun i hi => ?_⟩, fun T _ => (Finset.card_le_univ T).trans (by simp)⟩
  rw [Finset.mem_singleton.1 hi, value_u]
  exact one_pos

/-- The set of the only agent is a largest set of agents with bundles of positive value. -/
example : IsLargestPositiveSet u {0} := isLargestPositiveSet_u

/-- The empty set is not a largest set of agents with bundles of positive value. -/
example : ¬ IsLargestPositiveSet u ∅ := by
  unfold IsLargestPositiveSet IsSimultaneouslyPositive
  rintro ⟨-, h⟩
  have h1 := h {0} ⟨fun _ => 0, fun i hi => by
    rw [Finset.mem_singleton.1 hi, value_u]
    exact one_pos⟩
  simp at h1

/-- The only allocation is a maximum weighted Nash welfare allocation for the set of the only
agent. -/
example : IsMWNWAllocation u (fun _ => 1) {0} (fun _ => 0) := by
  rw [isMWNWAllocation_iff]
  refine ⟨isLargestPositiveSet_u, fun i hi => ?_, fun B _ => ?_⟩
  · rw [Finset.mem_singleton.1 hi, value_u]
    exact one_pos
  · rw [Subsingleton.elim B (fun _ => 0)]

end MathlibExtTest.GameTheory.FairDivision.WeightedPickingSequence
