/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.QuantumInformation.ToricCodeNishimori
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Cslib.CodingTheory.ToricCode

namespace CslibExtTest.QuantumInformation.ToricCodeNishimori

-- At side length two these are distinct edges even though they share the same dual face pair.
example : otherFace (L := 2) ((0,0), false) = (0,1) := by decide

example : otherFace (L := 2) ((0,1), false) = (0,0) := by decide

example (s : (ZMod 2 × ZMod 2) → ZMod 2) : zBoundary (s + 1) = zBoundary s := by
  exact (zBoundary_eq_iff (by decide) s (s + 1)).2 (Or.inr rfl)

-- At p = 1/5 and L = 2, the exact prefactor is 128/390625, including the global flip factor.
example (E : Edge 2 → ZMod 2) :
    logicalZCosetProbability (1 / 5) E = (128 / 390625) *
      rbimPartition (Real.log 2) (fun e => bitSign (E e)) := by
  have hN : Real.exp (-2 * Real.log 2) = (1 / 5 : ℝ) / (1 - 1 / 5) := by
    calc
      _ = (Real.exp (-Real.log 2)) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have h := logicalZCosetProbability_eq_rbimPartition (by decide) (by norm_num) hN E
  norm_num at h ⊢
  exact h

end CslibExtTest.QuantumInformation.ToricCodeNishimori
