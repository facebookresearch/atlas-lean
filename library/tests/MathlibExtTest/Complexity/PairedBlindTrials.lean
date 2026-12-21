/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.PairedBlindTrials

open ComplexityTheory.PairedTrials Finset

private def sweet (x : Bool) : ℚ := if x then 3 / 4 else 1 / 4
private def sour (x : Bool) : ℚ := sweet (!x)
private def best (_ : List ((Bool × Bool) × Bool)) (z : Bool × Bool) := !z.1 && z.2
private def adaptive (h : List ((Bool × Bool) × Bool)) (z : Bool × Bool) :=
  if h.isEmpty then z.1 else !z.2

#guard pass sweet sour best 0 [] = 1
#guard pass sweet sour best 1 [] = 3 / 4
#guard pass sweet sour best 2 [] = 9 / 16
#guard pass sweet sour (fun _ _ ↦ false) 2 [] = 1 / 4
#guard pass sweet sweet adaptive 3 [] = 1 / 8
#guard pass (fun b ↦ if b then 1 else 0) (fun b ↦ if b then 0 else 1) best 4 [] = 1

-- A seed can determine multiple correlated replies; it need not be a fresh fair coin per reply.
example (g : Bool → List ((Bool × Bool) × Bool) → Bool × Bool → Bool) :
    (∑ r, (if r then (1 / 3 : ℚ) else 2 / 3) * pass sweet sweet (g r) 50 []) =
      1 / (2 : ℚ) ^ 50 := by
  apply fifty_blind sweet _ _ _ g <;> norm_num [Fintype.sum_bool, sweet]
