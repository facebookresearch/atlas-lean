/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoStepIrreversibleProduction
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example : ∃ K : Fin 3 → Fin 3 → ℝ,(∃ i j,K i j≠K j i) ∧
    ∀ i j,(∑ l,∑ k,K i k*K k l*K l j)=1/3 := by
  obtain ⟨K,pos,_,cols,two,ent⟩ := two_step_irreversible_production 1 zero_lt_one
  refine ⟨K,?_,?_⟩
  · by_contra! sym; have eq i j : log (K i j/K j i)=0 := by rw [sym i j,div_self (pos j i).ne',log_one]
    simp_rw [eq,mul_zero,sum_const_zero] at ent; norm_num at ent
  · intro i j; simp_rw [←sum_mul,two,←mul_sum,cols,mul_one]
