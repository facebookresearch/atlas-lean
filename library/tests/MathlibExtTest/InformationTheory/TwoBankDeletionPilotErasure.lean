/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoBankDeletionPilotErasure
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open InformationTheory Set

-- Losing the only left meter is harmless with two right sites, despite unequal right weights.
example (a : Fin 1 → ℝ) (b : Fin 2 → ℝ) (center : (∑ i,a i)+(∑ j,b j)=0)
    (right : ∀ j : Fin 2,(1-(![1/6,1/3] : Fin 2 → ℝ) j)*(∑ i,a i)+(1/2)*b j=0) :
    (∀ i,a i=0) ∧ ∀ j,b j=0 := by
  have h := two_bank_deletion_pilot_erasure (fun _ : Fin 1 => (1/2:ℝ)) ![1/6,1/3] (0 : Fin 1)
    (fun _ => by norm_num) (by intro j; fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_succ])
  apply h.mpr (by decide) a b center
  · intro i ne; exact (ne (Subsingleton.elim _ _)).elim
  · intro j; convert right j using 1; norm_num [Fin.sum_univ_succ]
