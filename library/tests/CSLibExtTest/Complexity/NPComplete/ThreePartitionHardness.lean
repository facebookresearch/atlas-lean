/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Complexity.NPComplete.ThreePartitionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# 3-PARTITION hardness tests

The reduction from SAT transfers NP-hardness to 3-PARTITION, and with membership in NP it gives
NP-completeness. The reduction with polynomially bounded numbers gives the plain reduction back,
and bounds the numbers of every decoded output by one polynomial in the input length.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreePartitionHardness

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.ThreePartition

-- Transfer hardness for arbitrary NP languages through binary SAT.
example : NPHard threePartitionDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_threePartition

-- Membership in NP and hardness.
example : NPComplete threePartitionDec :=
  NPComplete.mk threePartition_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_threePartition)

-- The reduction with polynomially bounded numbers is in particular a reduction.
example : PolyManyOneRed Cslib.CookLevin.satDec threePartitionDec := by
  obtain ⟨f, hf, he, -⟩ := satDec_polyManyOneRed_threePartition_bounded
  exact ⟨f, hf, he⟩

-- Its bound covers the sum of the numbers of an output: at most `|a| + 1` numbers, each at most
-- `p (|x|)`.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    (∀ x, Cslib.CookLevin.satDec x = threePartitionDec (f x)) ∧
    ∃ p : Polynomial ℕ, ∀ x (i : ThreePartitionInstance),
      MetaMathlibExt.BitstringEncoding.bitDecode (f x) = some i →
        i.1.sum + i.2 ≤ (i.1.length + 1) * p.eval x.length := by
  obtain ⟨f, hf, he, p, hp⟩ := satDec_polyManyOneRed_threePartition_bounded
  refine ⟨f, hf, he, p, fun x i hi => ?_⟩
  obtain ⟨ha, hB⟩ := hp x i hi
  have hsum := List.sum_le_length_nsmul i.1 (p.eval x.length) ha
  rw [smul_eq_mul] at hsum
  rw [Nat.add_one_mul]
  omega

end CSLibExtTest.Complexity.NPComplete.ThreePartitionHardness
