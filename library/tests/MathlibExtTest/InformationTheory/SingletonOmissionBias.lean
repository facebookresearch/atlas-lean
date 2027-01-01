/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingletonOmissionBias
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- For two draws of a biased coin, the same-size singleton estimate is biased:
-- its expectation is 3/8 whereas the expected true unseen mass is only 3/16.
example : let p := fun b : Bool => if b then (1/4:ℝ) else 3/4
    let avg := fun f : (Fin 2 → Bool) → ℝ => ∑ w, (∏ i, p (w i)) * f w
    let single := fun w : Fin 2 → Bool =>
      (∑ i, if ∀ j, j ≠ i → w j ≠ w i then (1:ℝ) else 0) / 2
    let miss := fun w : Fin 2 → Bool => ∑ a, if ∀ i, w i ≠ a then p a else 0
    avg single = 3/8 ∧ avg miss = 3/16 := by
  intro p avg single miss
  have h := singleton_omission_bias p (by intro b; cases b <;> norm_num [p])
    (by norm_num [p,Fintype.sum_bool]) 1
  have first : (∑ w : Fin 1 → Bool, (∏ i, p (w i)) *
      ∑ a, if ∀ i, w i ≠ a then p a else 0) = 3/8 := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    norm_num [p,Fintype.sum_bool,Fin.forall_fin_one,Equiv.funUnique]
  have h₁ : avg single = 3/8 := by
    simpa only [avg,single,Nat.cast_one,show (1:ℝ)+1=2 by norm_num] using h.1.trans first
  have h₂ : avg single - avg miss = ∑ a, p a^2*(1-p a)^1 := by
    simpa only [avg,single,miss,Nat.cast_one,show (1:ℝ)+1=2 by norm_num] using h.2.1
  norm_num [p,Fintype.sum_bool] at h₂
  exact ⟨h₁,by linarith only [h₁,h₂]⟩
