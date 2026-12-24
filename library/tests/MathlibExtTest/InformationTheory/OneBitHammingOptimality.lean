/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.OneBitHammingOptimality
import Mathlib.Data.Fin.VecNotation

open InformationTheory
open scoped BigOperators

private def majorityLoss (n : ℕ) : ℕ :=
  ∑ x : Fin n → Bool,
    hammingDist x (fun _ : Fin n =>
      decide (hammingDist x (fun _ => true) < hammingDist x (fun _ => false)))

-- On three bits the global minimum is six total mismatches over eight inputs.
example (e : (Fin 3 → Bool) → Bool) (c : Bool → Fin 3 → Bool) :
    6 ≤ ∑ x : Fin 3 → Bool, hammingDist x (c (e x)) := by
  have h := (one_bit_hamming_optimality 3).2.1 e c
  change majorityLoss 3 ≤ _ at h
  have hval : majorityLoss 3 = 6 := by decide +kernel
  simpa only [hval] using h

-- Even length: these nonantipodal centers agree in the last coordinate but are optimal.
example :
    (∑ x : Fin 4 → Bool, min (hammingDist x (fun _ => false))
      (hammingDist x ![true, true, true, false])) = majorityLoss 4 := by
  exact ((one_bit_hamming_optimality 4).2.2 (fun _ => false)
    ![true, true, true, false]).mpr (by decide +kernel)

-- Odd length: one coordinate of agreement already rules out optimality.
example :
    (∑ x : Fin 3 → Bool, min (hammingDist x (fun _ => false))
      (hammingDist x ![true, true, false])) ≠ majorityLoss 3 := by
  intro he
  have h := ((one_bit_hamming_optimality 3).2.2 (fun _ => false) ![true, true, false]).mp he
  exact (by decide +kernel :
    ¬ (3 ≤ 2 * ((hammingDist (fun _ : Fin 3 => false) ![true, true, false] + 1) / 2))) h
