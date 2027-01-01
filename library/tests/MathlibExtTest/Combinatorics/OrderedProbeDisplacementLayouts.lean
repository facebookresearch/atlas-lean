/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OrderedProbeDisplacementLayouts
import Mathlib.Tactic

/-! # Optimal forward-probe displacement layouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static dictionary example, pp. 66–67. Vadhan discusses collision-free static lookup. This deterministic placement problem fixes the occupied slots and disallows backward movement; it makes no claim about online insertion dynamics. -/

open MathlibExt.Combinatorics.OrderedProbeDisplacementLayouts Finset
namespace OrderedProbeDisplacementLayoutsTest
-- Homes zero and one at slots one and two: `cost` is two for rank pairing and four for the swap.
example : cost ![(1:ℝ),2] ![0,1] (Equiv.refl _)=2 ∧ cost ![(1:ℝ),2] ![0,1] (Equiv.swap 0 1)=4 := by
  simp [cost,Fin.sum_univ_two]; norm_num

-- Two equal homes: the swap is forward-feasible and `ordered`'s equality criterion holds, so it
-- costs the same as rank pairing.
example : cost ![(1:ℝ),2] ![0,0] (Equiv.refl _)=cost ![(1:ℝ),2] ![0,0] (Equiv.swap 0 1) := by
  have ss : Monotone ![(1:ℝ),2] := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  have sh : Monotone ![(0:ℝ),0] := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  have fwd : ∀ i, ![(0:ℝ),0] (Equiv.swap 0 1 i) ≤ ![(1:ℝ),2] i := by
    intro i; fin_cases i <;> simp
  refine ((ordered _ _ ss sh _ fwd).2.2.2).mpr ?_
  intro i j h; exfalso; revert h
  fin_cases i <;> fin_cases j <;> simp
end OrderedProbeDisplacementLayoutsTest
