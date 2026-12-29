/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.SharedPriorityMenuBatchIdentificationThreshold
meta import CSLibExt.Algorithms.Lean.Probability.SharedPriorityMenuBatchIdentificationThreshold

import Mathlib.Tactic
open MenuBatch Finset Equiv

example : reading (fun _ : Perm (Fin 2) => (0 : ℚ)) (fun _ : Fin 1 => (0 : Fin 2))
    (fun _ => {1}) = 0 := by simp [reading]

private def law (r : Perm (Fin 6)) : ℚ := if r = 1 then 1 else 0
example : reading law (fun i : Fin 3 => (⟨2*i.val,by omega⟩ : Fin 6))
    (fun i => {(⟨2*i.val+1,by omega⟩ : Fin 6)}) = 1 := by
  classical
  unfold reading law
  rw [sum_eq_single_of_mem (1 : Perm (Fin 6)) (mem_univ _)]
  · have h : ∀ i : Fin 3, ∀ x ∈ ({(⟨2*i.val+1,by omega⟩ : Fin 6)} : Finset (Fin 6)),
        (⟨2*i.val,by omega⟩ : Fin 6) < x := by
      intro i x hx; obtain rfl:=mem_singleton.mp hx; change 2*i.val<2*i.val+1; omega
    simp only [Perm.one_apply,ite_true,ite_eq_left h]
  · intro r _ ne; split_ifs <;> simp_all
