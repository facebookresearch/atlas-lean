/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DantzigSymmetricGame
import Mathlib.Tactic.NormNum

/-!
# Tests for Dantzig's symmetric game

For the program `min {x : x ≥ 1, x ≥ 0}`, with dual `max {y : y ≤ 1, y ≥ 0}`:
* the payoff matrix has the entries `-b`, `c`, `bᵀ` and `-cᵀ` in its last row and column;
* the uniform mixed strategy `(1/3, 1/3, 1/3)` solves the game;
* the pure strategy on `t` does not, since `tb ≤ Ax` fails.
-/

open Matrix Convexity MathlibExt.GameTheory

-- The data `A = (1)`, `b = (1)` and `c = (1)`.
private def oneA : Matrix Unit Unit ℚ := of fun _ _ => 1
private def oneB : Unit → ℚ := fun _ => 1
private def oneC : Unit → ℚ := fun _ => 1

example : (dantzigGame oneA oneB oneC).1 (.inl (.inl ())) (.inr ()) = -1 := by
  rw [(dantzigGame oneA oneB oneC).2.1]
  simp [oneB]

example : (dantzigGame oneA oneB oneC).1 (.inr ()) (.inl (.inr ())) = -1 := by
  rw [(dantzigGame oneA oneB oneC).2.1]
  simp [oneC]

example : (dantzigGame oneA oneB oneC).1 (.inl (.inr ())) (.inl (.inl ())) = -1 := by
  rw [(dantzigGame oneA oneB oneC).2.1]
  simp [oneA]

-- The uniform mixed strategy on the three actions.
private noncomputable def uniform : StdSimplex ℚ ((Unit ⊕ Unit) ⊕ Unit) where
  weights := Finsupp.equivFunOnFinite.symm fun _ => 1 / 3
  nonneg := fun _ => by norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp

example : IsSymmetricZeroSumSolution (dantzigGame oneA oneB oneC).1 uniform := by
  refine ((dantzigGame oneA oneB oneC).2.2.2 uniform).2 ⟨fun _ => ?_, fun _ => ?_, ?_⟩ <;>
    simp [uniform, oneA, oneB, oneC, mulVec, vecMul, dotProduct]

example : ¬ IsSymmetricZeroSumSolution (dantzigGame oneA oneB oneC).1
    (StdSimplex.single (.inr ())) := by
  rw [(dantzigGame oneA oneB oneC).2.2.2]
  intro h
  have := h.1 ()
  simp [oneA, oneB, mulVec, dotProduct] at this
  norm_num at this
