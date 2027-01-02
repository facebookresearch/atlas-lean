/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.SymmetricKey.LinearCryptanalysis
import Mathlib.Tactic.NormNum

/-! # Tests for the linear-cryptanalysis majority vote -/

namespace Cslib.Crypto.LinearCryptanalysisTests

open MeasureTheory Cslib.Crypto.LinearCryptanalysis

/- On one-bit blocks with the identity cipher and the masks `S₀ = S₁ = {0}`, `S₂ = ∅`, the relation
`m₀ ⊕ m₀ = 0` holds for every message, so `ε = 1 / 2`: majority vote recovers the (empty) key parity
with probability at least `1 - e^{-t/2}`. -/
example (t : ℕ) :
    1 - Real.exp (-2 * t * (1 / 2 : ℝ) ^ 2) ≤
      (Measure.pi fun _ : Fin t =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin 1 → Bool)).toMeasure).real
        {ms | t < 2 * (Finset.univ.filter fun i : Fin t =>
          (∑ j ∈ ({0} : Finset (Fin 1)), ((ms i j).toNat : ZMod 2)) +
              ∑ j ∈ ({0} : Finset (Fin 1)), ((ms i j).toNat : ZMod 2) =
            ∑ _j ∈ (∅ : Finset (Fin 1)), ((false : Bool).toNat : ZMod 2)).card} := by
  refine majority_vote_recovers_key_parity (fun _ m => m) {0} {0} ∅ (1 / 2) (by norm_num)
    (fun k => ?_) (fun _ => false) t
  have hall : (Finset.univ.filter fun m : Fin 1 → Bool =>
      (∑ i ∈ ({0} : Finset (Fin 1)), ((m i).toNat : ZMod 2)) +
          ∑ i ∈ ({0} : Finset (Fin 1)), ((m i).toNat : ZMod 2) =
        ∑ i ∈ (∅ : Finset (Fin 1)), ((k i).toNat : ZMod 2)) =
      Finset.univ := by
    refine Finset.filter_true_of_mem fun m _ => ?_
    simp only [Finset.sum_singleton, Finset.sum_empty]
    cases m 0 <;> decide
  rw [hall, Finset.card_univ]
  norm_num

/- The bound is vacuous for `ε = 0`, where it reads `0 ≤ probability`. -/
example : 1 - Real.exp (-2 * (5 : ℕ) * (0 : ℝ) ^ 2) = 0 := by
  norm_num

end Cslib.Crypto.LinearCryptanalysisTests
