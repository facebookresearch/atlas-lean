/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PancakeFlippingBinaryStringsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# PREFIX REVERSAL DISTANCE FOR BINARY STRINGS hardness tests

The reduction from SAT transfers NP-hardness to PREFIX REVERSAL DISTANCE FOR BINARY STRINGS, and
with membership in NP it gives NP-completeness. The instance built from a 3-PARTITION instance is a
yes-instance for a yes-instance, and a no-instance for a wrong target or for a number of items that
is not a multiple of three.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings

open Cslib.Complexity

-- Transfer hardness for arbitrary NP languages through binary SAT.
example : NPHard pancakeFlippingBinaryStringsDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_pancakeFlippingBinaryStrings

-- Membership in NP and hardness.
example : NPComplete pancakeFlippingBinaryStringsDec :=
  NPComplete.mk pancakeFlippingBinaryStrings_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_pancakeFlippingBinaryStrings)

-- Without items, one flip turns `101` into `011`.
example : gadget (fun _ => 0) 5 0 = ([1, 0, 1], [0, 1, 1], 1) := by decide

example : PancakeFlippingBinaryStringsFeasible (gadget (fun _ => 0) 5 0) :=
  ⟨[2], by decide, by decide, by decide⟩

-- Three items of value `0` and target `0`: three runs of three zeros and two single zeros have to
-- become one run of eleven zeros.
example : gadget (fun _ => 0) 0 3 =
    ([1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
      [0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 9) := by decide

-- A yes-instance: `1 + 0 + 1 = 2`.
example : PancakeFlippingBinaryStringsFeasible (gadget ([1, 0, 1].getD · 0) 2 3) :=
  ((gadget_iff [1, 0, 1] 2).1 ⟨rfl, [0, 0, 0], rfl, by decide, by decide⟩).2

-- A wrong target: `1 + 0 + 0` is not `2`.
example : ¬ (WellFormed (gadget ([1, 0, 0].getD · 0) 2 3) ∧
    PancakeFlippingBinaryStringsFeasible (gadget ([1, 0, 0].getD · 0) 2 3)) := by
  intro h
  obtain ⟨-, assign, -, hlt, h3⟩ := (gadget_iff [1, 0, 0] 2).2 h
  have h0 := hlt 0 (by decide)
  have h1 := hlt 1 (by decide)
  have h2 := hlt 2 (by decide)
  have hs := (h3 0 (by decide)).2
  simp at h0 h1 h2 hs
  simp [Finset.sum_range_succ, h0, h1, h2] at hs

-- Seven items of value `0` and target `1`: the strings are compatible, but seven items do not form
-- triples.
example : WellFormed (gadget (List.replicate 7 0 |>.getD · 0) 1 7) := by
  unfold WellFormed; decide

example : ¬ PancakeFlippingBinaryStringsFeasible (gadget (List.replicate 7 0 |>.getD · 0) 1 7) :=
  fun h => absurd ((gadget_iff (List.replicate 7 0) 1).2 ⟨by unfold WellFormed; decide, h⟩).1 (by
    unfold ThreePartition.WellFormed; decide)

-- Numbers above the bound are cut to it.
example : build ([true, true, true], ([5, 1], 7)) = gadget ([3, 1].getD · 0) 3 2 := by decide

-- The malformed instance that stands for the bit strings that do not decode is a no-instance.
example : pancakeFlippingBinaryStringsDec (BitstringEncoding.bitEncode
    (([], [], 0) : PancakeFlippingBinaryStringsInstance)) = false := by
  simp [pancakeFlippingBinaryStringsDec, WellFormed]

end MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings
