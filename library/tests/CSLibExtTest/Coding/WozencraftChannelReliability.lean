/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Coding.WozencraftChannelReliability
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Wozencraft decoding at two transmitted bits -/

namespace Cslib.CodingTheory.WozencraftChannelReliabilityTest

open WozencraftChannelReliability Justesen BoundedDistanceBSC ProbabilityTheory Finset

private abbrev B := ZMod 2
private def bits : B ≃+ (Fin 1 → B) := (AddEquiv.funUnique (Fin 1) B).symm
private def T : Finset (Fin (1 + 1) → B) := Hamming.ball 0 1

-- At t=1 there is just the multiplier 1 and the code is {00,11}. One flip gives a tie;
-- two flips give a unique but incorrect candidate. The decoder accepts a clean word.
example : decode bits 1 T ![0, 1] = none ∧ decode bits 1 T ![1, 1] = some 1 ∧
    decode bits 1 ∅ ![0, 0] = none := by decide +kernel

-- Exact maximal error at crossover 1/4: the probability of at least one flip is 7/16.
example (a : B) : (bscMeasure 2 (1 / 4) (by norm_num) (by norm_num)).real
    {z | decode bits 1 T (wozencraftEncode bits 1 a + z) ≠ some a} = 7 / 16 := by
  have test : ∀ a : B, ∀ z : Fin 2 → B,
      (decode bits 1 T (wozencraftEncode bits 1 a + z) ≠ some a ↔ 1 ≤ hammingNorm z) := by
    decide +kernel
  have he : {z | decode bits 1 T (wozencraftEncode bits 1 a + z) ≠ some a} =
      {z | 1 ≤ hammingNorm z} := Set.ext fun z ↦ test a z
  rw [he, bsc_real_weight_ge_eq_binomTail]
  norm_num [binomTail, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Nat.choose]

-- For any field labeling, with a singleton noise set {0} and z=E₁(1), exactly one multiplier
-- competes. In dimension two this is one of three units, saturating the fixed-noise count.
example {F : Type*} [Field F] [Fintype F] [DecidableEq F] {t : ℕ} (φ : F ≃+ (Fin t → B)) :
    competitors φ {0} (wozencraftEncode φ 1 1) = {1} := by
  ext u
  simp only [competitors, mem_filter, mem_univ, true_and, mem_singleton, sub_eq_zero]
  constructor
  · rintro ⟨d, _, he⟩
    exact (((wozencraftEncode_eq_iff φ).mp he).2.resolve_left one_ne_zero).symm
  · rintro rfl; exact ⟨1, one_ne_zero, rfl⟩

end Cslib.CodingTheory.WozencraftChannelReliabilityTest
