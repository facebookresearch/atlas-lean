/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.EmpiricalPearsonSupport

open InformationTheory ProbabilityTheory Finset

-- A binary point mass has only one active category and zero empirical Pearson risk.
example (n : ℕ) (hn : 0 < n) := by
  let p := fun b : Bool => if b then (1 : ℝ) else 0
  have h := ((empirical_pearson_support (X := Bool) n hn).1 p
    ⟨by intro b; cases b <;> norm_num [p], by norm_num [p]⟩).2
  have active : (univ.filter (fun j => 0 < p j) : Finset Bool) = {true} := by
    ext j; cases j <;> norm_num [p]
  have sz : (univ.filter (fun j => 0 < p j)).card = 1 := by rw [active, card_singleton]
  rw [sz] at h
  norm_num at h
  exact h
