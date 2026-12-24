/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MinorityNoiseReturnDefect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Set

example {n : ℕ} (z : BoolCube n) (d : ℝ) (hd : d ∈ Ioo (0 : ℝ) 1) :
    let A : Finset (BoolCube n) := {z}
    let K := fun x y : BoolCube n => ∏ i,if x i=y i then 1-d else d
    (∑ x,∑ y,if (x∈A ↔ y∈A) then 0 else K x y)/(2:ℝ)^n = 2*(1/(2:ℝ)^n)*(1-(1-d)^n) := by
  intro A K
  have h := (minority_noise_return_defect A d ⟨hd.1.le,hd.2.le⟩).2.2.2 hd.1 hd.2
  simpa only [A,K,Finset.card_singleton,Nat.cast_one] using h.mpr (by simp [A])
