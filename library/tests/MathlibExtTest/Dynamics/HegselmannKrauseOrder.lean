/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.HegselmannKrauseOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checks for closed confidence windows and strict separation

Two opinions at the threshold see one another. With a smaller radius the two singleton
hulls stay separate and the first opinion never moves.
-/

open OpinionOrder WantedExt.Dynamics.HegselmannKrause

namespace MathlibExtTest.Dynamics.OpinionOrder

private noncomputable def initial (i : Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => if i = 0 then 0 else 2)

private noncomputable def x (t : ℕ) (i : Fin 2) :=
  (hegselmann_krause_opinion 1 zero_lt_one initial).1 t i 0

private lemma start (i : Fin 2) : x 0 i = if i = 0 then 0 else 2 := by
  unfold x
  rw [(hegselmann_krause_opinion 1 zero_lt_one initial).2.1]
  rfl

example : 1 ∈ near 2 (x 0) 0 ∧ step 2 (x 0) 0 = 1 := by
  have full : near 2 (x 0) 0 = Finset.univ := by
    ext j
    fin_cases j <;> norm_num [near, start]
  norm_num [step, full, Finset.expect_eq_sum_div_card, Fin.sum_univ_two, start]

example (s : ℕ) : 1 ∉ near 1 (x s) 0 ∧ x (s + 1) 0 = x s 0 := by
  have cp : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have gap : 1 < sInf (Set.image2 (fun a b => |a - b|) (hull (x 0) {0}) (hull (x 0) {0}ᶜ)) := by
    rw [cp]
    norm_num [hull, Set.image2_singleton, start, csInf_singleton]
  obtain ⟨hs, he⟩ := (trajectory zero_lt_one initial).2.2 0 {0} gap s (Nat.zero_le _)
    {0} (.inl rfl) 0 (by simp)
  refine ⟨fun h => (by simp : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))) (hs h), ?_⟩
  rw [Finset.filter_eq_self.mpr (by simp), Finset.expect_singleton] at he
  exact he

example (s : ℕ) : x s 0 ≤ x s 1 :=
  (trajectory zero_lt_one initial).2.1 0 s (Nat.zero_le _) 0 1
    (show x 0 0 ≤ x 0 1 by norm_num [start])

end MathlibExtTest.Dynamics.OpinionOrder
