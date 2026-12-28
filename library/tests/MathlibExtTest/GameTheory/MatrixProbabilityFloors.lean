/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatrixProbabilityFloors
import Mathlib.Tactic

open MathlibExt.GameTheory.MatrixProbabilityFloors

/-- `coordinates` on two actions with floors `1/4` and `0`: the distribution `(1/2, 1/2)`
has unique residual coordinates. -/
example : ∃! x : Bool → ℝ, ((∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1) ∧
    ∀ i, (fun _ : Bool => (1 / 2 : ℝ)) i = (if i then 0 else 1 / 4) + (1 - 1 / 4) * x i :=
  (coordinates (fun i : Bool => if i then (0 : ℝ) else 1 / 4) (fun _ => 1 / 2) (1 / 4)
    (by simp) (by norm_num)).1 ⟨fun i => by cases i <;> norm_num, by norm_num⟩

/-- `reduction` on a concrete `2 × 2` game with floors `1/4` and residual masses `1/2`. -/
example :
    let A := fun i j : Bool => if i = j then (1 : ℝ) else 0
    let x := fun i : Bool => if i then (1 : ℝ) else 0
    let C := ∑ i, (1 / 4 : ℝ) * ∑ j, (1 / 4 : ℝ) * A i j
    let M := fun i j => C + 1 / 2 * (∑ k, (1 / 4 : ℝ) * A i k) +
      1 / 2 * (∑ k, (1 / 4 : ℝ) * A k j) + 1 / 2 * (1 / 2) * A i j
    (∑ i, (1 / 4 + 1 / 2 * x i) * ∑ j, (1 / 4 + 1 / 2 * x j) * A i j) =
      ∑ i, x i * ∑ j, x j * M i j :=
  reduction _ (fun _ => 1 / 4) _ (fun _ => 1 / 4) _ (1 / 2) (1 / 2) (by simp) (by simp)

/-- `guarantee` on the two-row game with constant row payoffs `1` and `3`: forcing the low row
with probability `1/4` and putting all residual mass on the high row guarantees `5/2`. -/
example : ∀ j : Unit, (1 - 1 / 4) * 3 + 1 / 4 * 1 ≤
    ∑ i : Bool, ((if i then (0 : ℝ) else 1 / 4) + (1 - 1 / 4) * (if i then 1 else 0)) *
      (fun (i : Bool) (_ : Unit) => if i then (3 : ℝ) else 1) i j :=
  guarantee (fun (i : Bool) (_ : Unit) => if i then (3 : ℝ) else 1)
    (fun i => if i then 0 else 1 / 4) (fun i => if i then 1 else 0) (1 / 4) 1 3
    (fun i => by cases i <;> norm_num) (by simp) (by norm_num)
    (fun i _ => by cases i <;> norm_num) (fun _ => by simp)
