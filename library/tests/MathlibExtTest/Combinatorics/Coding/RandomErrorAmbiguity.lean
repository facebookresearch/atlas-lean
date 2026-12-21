/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.RandomErrorAmbiguity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-! # Closed-ball and shell sampling for the two-bit repetition code -/

namespace MathlibExtTest.Combinatorics.Coding.RandomErrorAmbiguity

open MathlibExt.Combinatorics.Coding.RandomErrorAmbiguity Finset

private abbrev W := Fin 2 → ZMod 2
private def C : Finset W := {![0, 0], ![1, 1]}
private def ball : Finset W := Hamming.ball 0 1
private def shell : Finset W := univ.filter fun z ↦ hammingNorm z = 1

-- At 00, no flip is unambiguous; either single flip yields a received word compatible with
-- both codewords. Thus closed-ball sampling gives 1/3 unambiguous and shell sampling gives 0/2.
example : ball.card = 3 ∧ (unambiguousErrors C ball 1 ![0, 0]).card = 1 ∧
    shell.card = 2 ∧ (unambiguousErrors C shell 1 ![0, 0]).card = 0 := by decide +kernel

-- Instantiate the counting theorem: there are six (word,error) pairs and four possible centers.
example : ∃ c ∈ C, ((unambiguousErrors C ball 1 c).card : ℝ) / 3 ≤ 2 / 3 := by
  have hc : C.Nonempty := ⟨![0, 0], by decide⟩
  have he : ball.Nonempty := ⟨0, by decide⟩
  have hw (z : W) (hz : z ∈ ball) : hammingNorm z ≤ 1 := by
    simpa only [hammingDist_zero_left] using Hamming.mem_ball.mp hz
  obtain ⟨c, hc', h⟩ := exists_fraction_le C ball 1 hc he hw
  refine ⟨c, hc', ?_⟩
  norm_num [show C.card = 2 by decide, show ball.card = 3 by decide, ZMod.card] at h ⊢
  exact h

end MathlibExtTest.Combinatorics.Coding.RandomErrorAmbiguity
