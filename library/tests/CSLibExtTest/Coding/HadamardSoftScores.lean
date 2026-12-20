/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.HadamardSoftScores

/-! # A negative Hadamard score and a noisy four-block table -/

namespace Cslib.CodingTheory.HadamardTests.SoftScores

open Hadamard Finset Real

private abbrev A := Fin 2 → ZMod 2
private def received (x : A) : ZMod 2 := x 0 * x 1

-- AND is not homogeneous linear. Its distances are three to parity and one to each of the
-- other three codewords, hence a negative score in exactly the parity slot.
private lemma score_and (a : A) : softScore received a = if a = 1 then -1 / 4 else 1 / 4 := by
  have hd : ∀ b : A, hammingDist received (encode b) = if b = 1 then 3 else 1 := by decide +kernel
  rw [softScore, hd]; split_ifs <;> norm_num

example : (¬∃ a : A, received = encode a) ∧ softScore received (1 : A) = -1 / 4 ∧
    ∀ a : A, a ≠ 1 → softScore received a = 1 / 4 := by
  refine ⟨by decide +kernel, by simp [score_and], fun a ha ↦ by simp [score_and, ha]⟩

-- The clipped energy is 3/16, strictly less than the signed energy 1/4.
example : (∑ a : A, max 0 (softScore received a) ^ 2) = 3 / 16 := by
  simp_rw [score_and]
  have h (a : A) : max 0 (if a = 1 then -1 / 4 else 1 / 4 : ℝ) ^ 2 =
      if a = 1 then 0 else 1 / 16 := by split_ifs <;> norm_num
  simp_rw [h]
  rw [sum_ite]
  have hc : #{a : A | ¬a = 1} = 3 := by decide
  simp [hc]; norm_num

-- The transmitted symbol is always 11. Three blocks are exact, but the true symbol of the
-- first block has negative raw score. Its weight is clipped to zero before testing the criterion.
private def blocks (i : Fin 4) : A → ZMod 2 := if i = 0 then received else encode (1 : A)

example : let w (i : Fin 4) (a : A) := max 0 (softScore (blocks i) a)
    w 0 1 = 0 ∧ (∑ i, ∑ a, w i a ^ 2) < (∑ i, w i 1) ^ 2 := by
  intro w
  refine ⟨by norm_num [w, blocks, score_and], ?_⟩
  have h := (clipped_blocks (N := 4) (by decide) (Equiv.refl A) blocks (fun _ ↦ 1)).2.2.2.1 1
    (by norm_num : (0 : ℝ) ≤ 1)
  have hd : hammingDist (Function.uncurry blocks) (fun p ↦ encode (1 : A) p.2) = 3 := by
    decide +kernel
  apply (show 1 * (∑ i, ∑ a, w i a ^ 2) < (∑ i, w i 1) ^ 2 → _ by simp)
  apply h
  change (hammingDist (Function.uncurry blocks) (fun p ↦ encode (1 : A) p.2) : ℝ) / _ < _
  rw [hd, Real.sqrt_div (by norm_num)]
  have hfour : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hfour]

end Cslib.CodingTheory.HadamardTests.SoftScores
