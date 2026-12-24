/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SpareDispatchAlphabetThreshold
import Mathlib.Tactic

-- Enumerate physical deliveries, comparing filled orders with the best feasible split.
private def serves (k x y z : ℕ) := min x z+min y (k-z)
private def check (k : ℕ) (send : ℕ → ℕ → ℕ) (e : ℕ) := (List.range (k+1)).all fun x =>
  (List.range (k+1)).all fun y => (List.range (k+1)).all fun v =>
    decide (serves k x y v ≤ serves k x y (send x y)+e)
private def route (x y : ℕ) := if x≤2 then 1 else if y≤2 then 7 else 4

example : check 8 route 1=true ∧ check 8 route 0=false ∧
    (List.range 4).all (fun fixed => !(check 3 (fun _ _ => fixed) 1)) := by decide

-- The clairvoyant benchmark at k = 8 with shortages 5 and 6.
example : IsGreatest {s | ∃ z ≤ 8, s = min 5 z + min 6 (8 - z)} 8 :=
  MathlibExt.Probability.clairvoyant_dispatch 8 5 (by norm_num) 6 (by norm_num)
