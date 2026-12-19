/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConcatenatedChannelReliability
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Threefold repetition with independent BSC flips

The outer code repeats one Boolean message three times and uses majority decoding. The inner
code transmits one bit unchanged. At crossover probability $1/8$ the inner-symbol error bound
holds with $\gamma=1/3$. The tests check both the reliability theorem and a specific failure.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

open MathlibExt.InformationTheory.ConcatenatedChannelReliability Finset Real

namespace ConcatenatedChannelTest

private def enc (a : Bool) (_ : Fin 3) := a
private def innerEnc (a : Bool) (_ : Fin 1) := a
private def inner (y : Fin 1 → Bool) := y 0
private def majority (v : Fin 3 → Bool) := (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2)

private lemma radius : ∀ a v, hammingDist v (enc a) ≤ 1 → majority v = a := by decide +kernel

-- For either message, the inner bit is wrong with probability 1/8. The outer code tolerates
-- one wrong inner decision out of three.
example (a : Bool) :
    (∑ y ∈ univ.filter (fun y ↦ hardDecode inner majority y ≠ a),
      ∏ i, blockMass (1 / 8 : ℝ) (innerEnc (enc a i)) (y i)) ≤ exp (-1 / 6) := by
  have herr (b : Bool) :
      (∑ y ∈ univ.filter (fun y ↦ inner y ≠ b), blockMass (1 / 8 : ℝ) (innerEnc b) y) ≤
        (1 / 3 : ℝ) / 2 := by
    have he : (univ.filter (fun y ↦ inner y ≠ b)) = {innerEnc (!b)} := by decide +revert
    rw [he, sum_singleton]
    cases b <;> norm_num [blockMass, innerEnc, Fin.prod_univ_succ]
  have hp : (1 / 8 : ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc]
  have h := bsc_failure_le enc innerEnc inner majority hp (by norm_num : (0 : ℝ) ≤ 1 / 3) herr
    (fun b v hv ↦ radius b v (by norm_num at hv; exact_mod_cast hv)) a
  norm_num at h ⊢
  exact h

-- This two-flip pattern gives the wrong message with positive probability.
private def twoFlips : Fin 3 → Fin 1 → Bool := ![innerEnc true, innerEnc true, innerEnc false]

example : hardDecode inner majority twoFlips ≠ false ∧
    (∏ i, blockMass (1 / 8 : ℝ) (innerEnc false) (twoFlips i)) = 7 / 512 := by
  constructor
  · decide +kernel
  · norm_num [twoFlips, innerEnc, blockMass, Fin.prod_univ_succ]

end ConcatenatedChannelTest
