/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ReachableRoot
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix ProbabilityTheory

-- State zero is transient: the root need not reach it.
example {u v : Fin 2 → ℝ} (hu : u ᵥ* !![-1, 1; 0, 0] = 0)
    (hv : v ᵥ* !![-1, 1; 0, 0] = 0) (he : u 1 = v 1) : u = v := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![-1,1;0,0]
  have hQ : IsRateMatrix Q := by
    constructor
    · intro i j hn
      fin_cases i <;> fin_cases j <;> norm_num [Q] at *
    · intro i
      fin_cases i <;> norm_num [Q, Fin.sum_univ_two]
  apply hQ.stationary_ext_of_reachable_root 1 _ hu hv he
  intro i
  fin_cases i
  · exact Relation.ReflTransGen.single ⟨by decide, by norm_num [Q]⟩
  · exact .refl
