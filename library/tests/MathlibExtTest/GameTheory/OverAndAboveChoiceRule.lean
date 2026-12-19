/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.OverAndAboveChoiceRule
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the over-and-above choice rule

Three individuals compete for two positions, one of them reserved for the members of the only
reserve-eligible category. Individual `1` has the highest merit score and individual `2` the next
highest; both are members of the category, and individual `0` is in the general category. When all
three apply, the open position goes to individual `1` on merit and the reserved position to
individual `2`: the member chosen on merit does not use up the reserved position, and individual
`0` gets none.
-/

namespace MathlibExtTest.GameTheory.OverAndAboveChoiceRule

open Finset MathlibExt.GameTheory.OverAndAboveChoiceRuleWanted

-- Merit scores, distinct and nonnegative.
private noncomputable def merit : Fin 3 → ℝ := ![1, 3, 2]

private theorem merit_nonneg (i : Fin 3) : 0 ≤ merit i := by
  fin_cases i <;> norm_num [merit]

private theorem merit_injective : Function.Injective merit := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [merit] at h

-- Individual `0` is in the general category, and individuals `1` and `2` are members of the
-- category.
private def category : Fin 3 → Option Unit := ![none, some (), some ()]

-- Two positions, one of them reserved for the category.
private noncomputable def rule :=
  overAndAboveChoiceRule merit merit_nonneg merit_injective category 2 (fun _ => 1) (by simp)

-- A top choice of one individual is the individual of highest merit in the pool.
private theorem eq_singleton_of_isTopChoice {I C : Finset (Fin 3)} {k : Fin 3}
    (h : IsTopChoice merit 1 I C) (hk : k ∈ I) (hI : I.Nonempty)
    (hmax : ∀ j ∈ I, j ≠ k → merit j < merit k) : C = {k} := by
  obtain ⟨hsub, hcard, htop⟩ := h
  rw [min_eq_left (Nat.one_le_iff_ne_zero.2 (card_ne_zero.2 hI))] at hcard
  obtain ⟨x, rfl⟩ := card_eq_one.1 hcard
  by_contra hxk
  have hne : x ≠ k := fun e => hxk (e ▸ rfl)
  exact (lt_asymm (htop x (mem_singleton_self x) k hk (by simpa using hne.symm))
    (hmax x (hsub (mem_singleton_self x)) hne))

-- The open position goes to individual `1`, of highest merit.
private theorem open_pick : rule.1.toFun none univ = {1} := by
  have h : IsTopChoice merit 1 univ (rule.1.toFun none univ) := by simpa using rule.2.1 univ
  refine eq_singleton_of_isTopChoice h (mem_univ 1) univ_nonempty fun j _ hj => ?_
  fin_cases j <;> first | exact absurd rfl hj | norm_num [merit]

-- The reserved position goes to individual `2`, the remaining member of the category.
example : rule.1.toFun (some ()) univ = {2} := by
  have h := rule.2.2 () univ
  rw [open_pick] at h
  have hpool : univ.filter (fun i => category i = some ()) \ {1} = {2} := by decide
  rw [hpool] at h
  exact eq_singleton_of_isTopChoice h (mem_singleton_self 2) (singleton_nonempty 2)
    fun j hj hj2 => absurd (mem_singleton.1 hj) hj2

end MathlibExtTest.GameTheory.OverAndAboveChoiceRule
