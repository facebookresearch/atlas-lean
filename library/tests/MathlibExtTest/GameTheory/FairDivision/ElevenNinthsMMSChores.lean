/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.ElevenNinthsMMSChores
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for eleven-ninths maximin share allocations of chores

Two agents both find the first of three chores twice as costly as each of the other two, with
costs `2, 1, 1`.

* Giving the first chore to one agent and the other two to the other costs each of them `2`, and
  every allocation gives some agent at least half of the total `4`, so both chores maximin shares
  are `2`.
* So the maximin shares for the values `-2, -1, -1` are `-2`, and some allocation gives each agent
  a bundle costing her at most `22/9`.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.FairDivision.ElevenNinthsMMSChores

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- The costs: `2` for the first chore and `1` for each of the other two, for both agents. -/
noncomputable def c (_ : Fin 2) (g : Fin 3) : ℝ := if g = 0 then 2 else 1

/-- The first chore to agent `0`, the other two to agent `1`. -/
def split : Fin 3 → Fin 2 := fun g => if g = 0 then 0 else 1

private theorem split_zero : bundle split 0 = {0} := by decide

private theorem split_one : bundle split 1 = {1, 2} := by decide

theorem c_nonneg (i : Fin 2) (g : Fin 3) : 0 ≤ c i g := by
  unfold c
  split_ifs <;> norm_num

theorem choreMaximinShare_c (i : Fin 2) : choreMaximinShare c i = 2 := by
  apply le_antisymm
  · refine choreMaximinShare_le_of_forall_le c i split fun j => ?_
    fin_cases j <;> norm_num [split_zero, split_one, bundleValue, c]
  · obtain ⟨A, hA⟩ := exists_forall_le_choreMaximinShare c i
    have htot : bundleValue c i (bundle A 0) + bundleValue c i (bundle A 1) = 4 := by
      have h := Finset.sum_fiberwise Finset.univ A (c i)
      rw [Fin.sum_univ_two] at h
      simp only [bundleValue, bundle]
      rw [h, Fin.sum_univ_three]
      norm_num [c]
    linarith [hA 0, hA 1]

example (i : Fin 2) : maximinShare (fun j g => -c j g) i = -2 := by
  have h := choreMaximinShare_eq_neg_maximinShare c i
  rw [choreMaximinShare_c] at h
  linarith

example : ∃ A : Fin 3 → Fin 2, ∀ i, bundleValue c i (bundle A i) ≤ 22 / 9 := by
  obtain ⟨A, hA⟩ := exists_bundleValue_le_eleven_ninths_choreMaximinShare c c_nonneg
  refine ⟨A, fun i => (hA i).trans ?_⟩
  rw [choreMaximinShare_c]
  norm_num

end MathlibExtTest.GameTheory.FairDivision.ElevenNinthsMMSChores
