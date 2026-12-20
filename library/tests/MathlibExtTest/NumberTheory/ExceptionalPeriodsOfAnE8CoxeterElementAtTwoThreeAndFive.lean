/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExceptionalPeriodsOfAnE8CoxeterElementAtTwoThreeAndFive

import Mathlib

open MetaMathlibExt

example : ∃ c : Matrix (Fin 8) (Fin 8) ℤ, c ^ 30 = 1 ∧ c ≠ 1 := by
  have h := exceptional_periods_of_an_e8_coxeter_element_at_two_three_and_five
  refine ⟨_, h.2.1, ?_⟩
  intro eq
  have e := congrArg (fun m : Matrix (Fin 8) (Fin 8) ℤ ↦ m 0 0) eq
  change (-1 : ℤ) = 1 at e
  omega
