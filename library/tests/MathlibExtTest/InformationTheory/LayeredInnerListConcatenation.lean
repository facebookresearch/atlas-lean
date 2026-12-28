/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LayeredInnerListConcatenation
import Mathlib.Tactic

/-! # Layered outer calls and the strict concatenated threshold

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §5.5, Problem 5.2(2), p. 159, asks for a concatenated list bound. The examples below are specific finite tests of the layered proof. -/

open MathlibExt.InformationTheory.LayeredInnerListConcatenation Finset
namespace LayeredInnerListConcatenationTest

private def lists : Fin 4 → List Bool := ![[false,true], [true], [], [true,false]]
private def outer (m : Bool) : Fin 4 → Bool := fun _ ↦ m
private def inner (a : Bool) : Unit → Bool := fun _ ↦ a
private def recv : Fin 4 → Unit → Bool := fun i _ ↦ (decide (i ≠ 2))
private def D (j : Fin 2) : Finset Bool :=
  univ.filter fun m ↦ 1 < agree (outer m) (layer lists false j)

-- Padding an empty list may add an agreement but does not make a symbol a true inner hit.
-- The true message has three hits, spread across the two layers as two agreements and one.
example : #{i | true ∈ lists i} = 3 ∧ agree (outer true) (layer lists false (0 : Fin 2)) = 2 ∧
    agree (outer true) (layer lists false (1 : Fin 2)) = 1 ∧ votes D true = 1 := by decide +kernel

-- With radius strictly below 2, only true is valid; at exactly one physical error a
-- strict threshold of one excludes it. This checks the strictness, not a rounded surrogate.
example : result outer inner recv D 2 = {true} ∧ result outer inner recv D 1 = ∅ := by
  have listed : ∀ b : Bool, b ∈ univ.biUnion D := by decide +kernel
  have E (b : Bool) : (∑ i : Fin 4, #{j : Unit | inner (outer b i) j ≠ recv i j}) =
      if b then 1 else 3 := by revert b; decide +kernel
  constructor <;> ext b <;> simp only [result,mem_filter,listed,true_and,E] <;>
    cases b <;> norm_num

end LayeredInnerListConcatenationTest
