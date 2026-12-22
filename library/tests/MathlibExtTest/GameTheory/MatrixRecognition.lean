/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatrixRecognition
import Mathlib.Tactic

open Convexity Matrix MathlibExt.GameTheory.ZeroSumLP MathlibExt.GameTheory.ZeroSumOptimal
open MathlibExt.GameTheory.MatrixRecognition

-- Neither the rows nor the columns are simply rotations of one payoff vector.
private def board : Matrix (Fin 3) (Fin 3) ℝ := !![0,2,5; 6,1,3; 4,7,0]

example (x y : StdSimplex ℝ (Fin 3)) (hx : IsMaximinStrategy board x)
    (hy : IsMinimaxStrategy board y) : ∀ i, 0 < x.weights i ∧ 0 < y.weights i := by
  obtain ⟨a,b⟩ := completely_mixed_of_cyclic_comparisons board 1 2 1 0 (by decide)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [board])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [board]) x y hx hy
  exact fun i => ⟨a i,b i⟩

-- Replacing strict improvement by weak improvement would allow an optimal pure strategy.
example : IsMaximinStrategy (0 : Matrix (Fin 3) (Fin 3) ℝ) (StdSimplex.single 0) ∧
    (StdSimplex.single (R := ℝ) (0 : Fin 3)).weights 1 = 0 := by
  obtain ⟨_, h, _⟩ := matrixGameValue_eq_of_certificate (A := 0) (t := 0)
    (StdSimplex.single (0 : Fin 3)) (StdSimplex.single (1 : Fin 3)) (by simp) (by simp)
  exact ⟨h, by norm_num [StdSimplex.weights_single,Finsupp.single_apply]⟩
