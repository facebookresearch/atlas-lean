/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedBatchMaxPower
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (G : Set.Icc (0:ℝ) 1 → ℝ) (box : ∀ x,G x∈Set.Icc (0:ℝ) 1) :
    let P := fun z : ℝ => z*(1/2+z/2); let Q := fun z : ℝ => z^2*(1/2+z^2/2)
    (∀ x : Set.Icc (0:ℝ) 1,P x=Q (G x) ∧ P ((x:ℝ)^2)=Q ((G x)^2)) ↔
      ∀ x : Set.Icc (0:ℝ) 1, (G x)^2=(x:ℝ) := by
  intro P Q
  have h := shared_batch_max_power (fun t : Set.Icc (0:ℝ) 1 => (t:ℝ)) G 1 2 1 2
    (by decide) (by decide) (![1/2,1/2] : Fin 2 → ℝ) (![1/2,0,1/2] : Fin 3 → ℝ)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num [Fin.sum_univ_succ]) (by norm_num [Fin.sum_univ_succ])
    (fun x => x.2) box (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  have fp z : z^1*(∑ i : Fin 2,(![1/2,1/2] : Fin 2 → ℝ) i*z^(i:ℕ))=P z := by
    simp [Fin.sum_univ_succ,P]; left; ring
  have fq z : z^2*(∑ i : Fin 3,(![1/2,0,1/2] : Fin 3 → ℝ) i*z^(i:ℕ))=Q z := by
    simp [Fin.sum_univ_succ,Q]; left; ring
  constructor
  · intro obs x; have e := (h.mp (by simpa only [fp,fq] using obs)).1 x
    simpa only [pow_one] using e.symm
  · intro eq x; dsimp [P,Q]; rw [eq]; exact ⟨rfl,rfl⟩
