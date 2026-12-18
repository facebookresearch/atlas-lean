/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HammingMeanDistortionConverse
import Mathlib.Data.Fin.VecNotation

open InformationTheory
open scoped BigOperators

private abbrev W := Fin 6 → Bool

-- The last three positions carry a,b,c; the first three are parity checks.
private def book (j : Fin 8) : W :=
  let a := j.val.testBit 0
  let b := j.val.testBit 1
  let c := j.val.testBit 2
  ![Bool.xor a c, Bool.xor b c, Bool.xor (Bool.xor a b) c, a, b, c]

private def nearestLoss (x : W) : ℕ :=
  (Finset.univ : Finset (Fin 8)).inf' Finset.univ_nonempty
    (fun j => hammingDist (book j) x)

-- Verify the concrete codebook, not just its cardinality or minimum distance.
set_option maxHeartbeats 4000000 in
private theorem six_bit_total : (∑ x : W, nearestLoss x) = 64 := by
  decide +kernel

-- An actual encoder attains mean one; no encoder/decoder using fewer than
-- eight messages attains that mean, even if it can sacrifice some words.
example :
    (∃ f : W → Fin 8, (∑ x : W, hammingDist (book (f x)) x) = 64) ∧
      (∀ (M : ℕ) (f : W → Fin M) (g : Fin M → W),
        (∑ x : W, hammingDist (g (f x)) x) ≤ 64 → 8 ≤ M) := by
  classical
  constructor
  · have best (x : W) : ∃ j : Fin 8, nearestLoss x = hammingDist (book j) x := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty : (Finset.univ : Finset (Fin 8)).Nonempty)
        (fun i => hammingDist (book i) x)
      exact ⟨j, hj⟩
    choose f hf using best
    refine ⟨f, ?_⟩
    calc
      (∑ x : W, hammingDist (book (f x)) x) = ∑ x : W, nearestLoss x :=
        Finset.sum_congr rfl fun x _ => (hf x).symm
      _ = 64 := six_bit_total
  · intro M f g h
    have hsize := (hamming_mean_distortion_converse f g).2.2 (by simpa using h)
    change 2 ^ 6 ≤ M * (6 + 2) at hsize
    omega
