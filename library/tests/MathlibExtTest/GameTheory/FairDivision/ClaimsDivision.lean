/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.ClaimsDivision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathlibExtTest.GameTheory.FairDivision.ClaimsDivision

open MathlibExt.GameTheory.FairDivision.ClaimsDivision Finset

private def claims (i : ℕ) : ℝ := if i = 0 then 2 else if i = 1 then 6 else 4
private def original (i : ℕ) : ℝ := if i = 0 then 1 else if i = 1 then 3 else 2

-- Estate six on claims 2,6,4. A change from proportional division to equal awards at size two
-- would replace the retained payments 1,3 by 2,2 even though the reduced estate is still four.
example : Allocates .proportional (range 3) claims 6 original ∧
    Allocates .awards (range 2) claims 4 (fun _ => 2) ∧
    ¬ Allocates .awards (range 2) claims 4 original := by
  have prop : Allocates .proportional (range 3) claims 6 original := by
    refine ⟨by norm_num [sum_range_succ, original], 1 / 2, fun i _ => ?_⟩
    unfold original claims; split_ifs <;> norm_num [pay]
  have aw : Allocates .awards (range 2) claims 4 (fun _ => 2) := by
    refine ⟨by norm_num, 2, fun i _ => ?_⟩; unfold claims; split_ifs <;> norm_num [pay]
  refine ⟨prop, aw, fun bad => ?_⟩
  have gap := estate_increment
    (fun i _ => (show 0 ≤ claims i by unfold claims; split_ifs <;> norm_num))
    bad aw le_rfl (i := 0) (by decide)
  norm_num [original] at gap

-- The equal-loss answer on the same two strictly positive claims is neither of the other two.
example : Allocates .losses (range 2) claims 4 (fun i => if i = 0 then 0 else 4) := by
  refine ⟨by norm_num [sum_range_succ], -2, fun i hi => ?_⟩
  have : i < 2 := mem_range.mp hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> norm_num [pay, claims]

-- A singleton is a sharp case for the upper increment bound, for each of the three rules.
example (r : Rule) {E D : ℝ} {x y : Unit → ℝ}
    (hx : Allocates r {()} (fun _ => 8) E x) (hy : Allocates r {()} (fun _ => 8) D y) :
    y () - x () = D - E := by
  have h := hx.1; have g := hy.1; simpa using congrArg₂ (· - ·) g h

-- Full payment can have multiple award cutoffs, yet both computations agree on every entry.
example (c : ℕ → ℝ) {S : Finset ℕ} (h : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ 3) :
    (∀ i ∈ S, pay .awards (c i) 3 = c i ∧ pay .awards (c i) 7 = c i) ∧
    Allocates .awards S c (∑ i ∈ S, c i) c := by
  have eq (i) (hi : i ∈ S) : pay .awards (c i) 3 = c i ∧ pay .awards (c i) 7 = c i := by
    have le := (h i hi).2
    norm_num [pay, min_eq_left le, min_eq_left (by linarith : c i ≤ 7)]
  exact ⟨eq, rfl, 3, fun i hi => (eq i hi).1.symm⟩

-- The positive-claim two-person estate can be scarce even when its singleton reduction is not.
example (y : ℕ → ℝ) (hy : Allocates .awards {0} claims 2 y) : y 0 = 2 := by
  let x : ℕ → ℝ := fun i => if i = 0 then 2 else 3
  have hx : Allocates .awards (range 2) claims 5 x := by
    refine ⟨by norm_num [x, sum_range_succ], 3, fun i _ => ?_⟩
    unfold x claims; split_ifs <;> norm_num [pay]
  have reduced : Allocates .awards {0} claims (∑ i ∈ ({0} : Finset ℕ), x i) y := by
    simpa [x] using hy
  exact eq_on_reduction (fun i _ => (show 0 ≤ claims i by unfold claims; split_ifs <;> norm_num))
    hx (by decide : ({0} : Finset ℕ) ⊆ range 2) reduced (by simp : 0 ∈ ({0} : Finset ℕ))

-- A zero total claim does not create spurious positive proportional payments.
example {z : ℕ → ℝ} (h : Allocates .proportional (range 3) (fun _ => 0) 0 z) : z 1 = 0 := by
  simpa using proportional_formula (fun _ _ => le_rfl) h 1 (by decide)

end MathlibExtTest.GameTheory.FairDivision.ClaimsDivision
