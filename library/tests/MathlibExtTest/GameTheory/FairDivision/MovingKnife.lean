/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.MovingKnife
import Mathlib.Tactic.FinCases

/-! # Earliest-stop ties, safe fractional cuts and allocation of the remainder -/

open Finset Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb
open MathlibExt.GameTheory.FairDivision.MovingKnife

namespace MathlibExtTest.MovingKnife

-- Two opponents want opposite extremes: player 0 immediately, player 2 at the far end.
private def rivals (_ : List (Fin 3 × ℝ)) (_ : Finset (Fin 3)) (x : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then x else 1

-- After the zero-length prefix goes to player 0, the honest player 1 calls at half the
-- remaining value, not at a third of the original cake. Player 2 takes what remains.
example (V : RWValuation) :
    let y := V.cutFrom 0 (1 / 2)
    Run (withSafeCall V 1 rivals) [] univ 0 [(0, 0, 0), (1, 0, y), (2, y, 1)] ∧
      V.eval 0 y = 1 / 2 := by
  intro y
  have spec (k : ℝ) (hk : 1 ≤ k) :
      V.cutFrom 0 (1 / k) ∈ Icc (0 : ℝ) 1 ∧ V.eval 0 (V.cutFrom 0 (1 / k)) = 1 / k := by
    apply (V.isLeast_cutFrom (by constructor <;> norm_num) _).1
    rw [V.eval_zero_one]
    exact ⟨by positivity, div_le_self zero_le_one hk⟩
  have half := spec 2 (by norm_num)
  have third := spec 3 (by norm_num)
  have hs : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have hs' : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
  have hc (h) : withSafeCall V 1 rivals h {1, 2} 0 1 = y := by
    norm_num [withSafeCall, y, V.eval_zero_one]
  have start : withSafeCall V 1 rivals [] univ 0 0 = 0 := by norm_num [withSafeCall, rivals]
  refine ⟨?_, half.2⟩
  have step2 : Run (withSafeCall V 1 rivals) [(0, 0)] {1, 2} 0 [(1, 0, y), (2, y, 1)] := by
    rw [← hc [(0, 0)]]
    apply Run.award (i := 1) (by decide) (by decide)
    · intro j hj
      fin_cases j <;> norm_num [withSafeCall, rivals, V.eval_zero_one, half.1] at *
    · intro j hj
      rw [hc]
      fin_cases j <;> norm_num [withSafeCall, rivals, V.eval_zero_one, y, half.1.2] at *
    · rw [hs', hc]
      exact Run.last ..
  have full := Run.award (call := withSafeCall V 1 rivals) (s := univ) (i := 0)
    (h := []) (x := 0) (tail := [(1, 0, y), (2, y, 1)]) (by decide) (by decide)
  simp only [start, hs] at full
  apply full
  · intro j _
    fin_cases j <;> norm_num [withSafeCall, rivals, V.eval_zero_one, third.1]
  · intro j _
    fin_cases j <;> norm_num [withSafeCall, rivals, V.eval_zero_one, third.1.1]
  · exact step2

-- Either player may receive a tied first call. For a one-player remainder no call is used.
example (i : Bool) : Run (fun _ _ _ _ => (1 / 2 : ℝ)) [] univ 0
    [(i, 0, 1 / 2), (!i, 1 / 2, 1)] := by
  apply Run.award (by decide) (mem_univ i) (by intros; constructor <;> norm_num)
    (by intros; exact le_rfl)
  have h : (univ : Finset Bool).erase i = {!i} := by cases i <;> decide
  rw [h]
  exact Run.last ..

end MathlibExtTest.MovingKnife
