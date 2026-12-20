/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EmpiricalEntropyDictionary
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open InformationTheory Finset Real MathlibExt.InformationTheory.MethodOfTypes

example {n : ℕ} (hn : n ≠ 0) :
    let p : Fin 3 → ℝ := ![9 / 25, 16 / 25, 0]
    let T := univ.filter fun w : Fin n → Fin 3 =>
      (∑ a, negMulLog (empirical (seqType w) a)) < log 2
    iidProb p (univ \ T) ≤ (49 / 50 : ℝ) ^ n := by
  classical
  intro p T
  have hp (i : Fin 3) : 0 ≤ p i := by fin_cases i <;> norm_num [p]
  have pn : ∑ i, p i = 1 := by norm_num [p, Fin.sum_univ_succ]
  have h₁ : √(9 / 25 : ℝ) = 3 / 5 := by
    rw [show (9 / 25 : ℝ) = (3 / 5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h₂ : √(16 / 25 : ℝ) = 4 / 5 := by
    rw [show (16 / 25 : ℝ) = (4 / 5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hs : (∑ i, √(p i)) = 7 / 5 := by
    simp [p, Fin.sum_univ_succ, h₁, h₂]; norm_num
  have h := (empirical_entropy_dictionary (Fin 3) hn (log 2)).2 p hp pn
  change iidProb p (univ \ T) ≤ (exp (-(log 2)) * (∑ i, √(p i)) ^ 2) ^ n at h
  rw [hs, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)] at h
  norm_num at h ⊢
  exact h
