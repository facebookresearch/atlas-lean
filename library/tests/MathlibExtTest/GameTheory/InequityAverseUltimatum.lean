/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.InequityAverseUltimatum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the ultimatum game with inequity-averse players

* A responder with envy $1$ and guilt $0$ loses by accepting the offer $3/10$, and is indifferent
  at the offer $1/3$; with envy $2$ the threshold is $2/5$.
* With a selfish proposer (envy and guilt $0$) and a responder with envy $1$ and guilt $1/2$, the
  proposer demanding $2/3$ and the responder accepting exactly the offers of at least $1/3$ form a
  subgame-perfect profile.
* With a proposer of guilt $3/4$, the proposer demanding $1/2$ and the responder accepting exactly
  the offers above $1/3$ form a subgame-perfect profile; the response to the offer $1/3$ is free.
* With a proposer of guilt $1/2$, the demand $3/5$, accepted, is subgame perfect against the
  responder accepting exactly the offers of at least $1/3$.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace MathlibExtTest.GameTheory.InequityAverseUltimatum

open scoped unitInterval
open MathlibExt.GameTheory.InequityAverseUltimatum
open MathlibExt.GameTheory.ContinuousUltimatum (profile)

-- The plan that accepts exactly the offers of at least `1/3`.
private noncomputable def atLeastThird (x : I) : Bool := decide ((1 : ℝ) / 3 ≤ 1 - x)

-- The plan that accepts exactly the offers above `1/3`.
private noncomputable def aboveThird (x : I) : Bool := decide ((1 : ℝ) / 3 < 1 - x)

/-- A responder with envy $1$ and guilt $0$ loses by accepting the offer $3/10$ and is indifferent
at $1/3$; with envy $2$ the threshold is $2/5$. -/
example : fsUtility 1 0 (3 / 10) (7 / 10) < 0 ∧ fsUtility 1 0 (1 / 3) (2 / 3) = 0 ∧
    (2 : ℝ) / (1 + 2 * 2) = 2 / 5 := by
  unfold fsUtility
  norm_num

/-- With a selfish proposer and a responder with envy $1$ and guilt $1/2$, the demand $2/3$ and
the plan accepting exactly the offers of at least $1/3$ form a subgame-perfect profile. -/
example : IsSubgamePerfect 0 0 1 (1 / 2)
    (profile ⟨2 / 3, by norm_num, by norm_num⟩ atLeastThird) := by
  rw [isSubgamePerfect_iff_of_lt le_rfl (by norm_num) zero_le_one (by norm_num)]
  refine ⟨fun x => ?_, ?_⟩
  · simp only [profile, atLeastThird, decide_eq_true_iff]
    norm_num
  · simp only [profile]
    norm_num

/-- With a proposer of guilt $3/4$, the demand $1/2$ and the plan accepting exactly the offers
above $1/3$ form a subgame-perfect profile. -/
example : IsSubgamePerfect 0 (3 / 4) 1 0
    (profile ⟨1 / 2, by norm_num, by norm_num⟩ aboveThird) := by
  rw [isSubgamePerfect_iff_of_gt le_rfl (by norm_num) zero_le_one (by norm_num)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · simp only [profile, aboveThird, decide_eq_true_iff]
    norm_num at hx ⊢
    linarith
  · simp only [profile, aboveThird, decide_eq_false_iff_not, not_lt]
    norm_num at hx ⊢
    linarith
  · simp only [profile]

/-- With a proposer of guilt $1/2$, the demand $3/5$ and the plan accepting exactly the offers of
at least $1/3$ form a subgame-perfect profile. -/
example : IsSubgamePerfect 0 (1 / 2) 1 0
    (profile ⟨3 / 5, by norm_num, by norm_num⟩ atLeastThird) := by
  rw [isSubgamePerfect_iff_of_eq le_rfl rfl zero_le_one (by norm_num)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · simp only [profile, atLeastThird, decide_eq_true_iff]
    norm_num at hx ⊢
    linarith
  · simp only [profile, atLeastThird, decide_eq_false_iff_not, not_le]
    norm_num at hx ⊢
    linarith
  · simp only [profile]; norm_num
  · simp only [profile]; norm_num
  · simp only [profile, atLeastThird]; norm_num

end MathlibExtTest.GameTheory.InequityAverseUltimatum
