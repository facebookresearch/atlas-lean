/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeneratorTableCertification
import Mathlib.Tactic

/-! # One bad short program among three descriptions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.10(1), pp. 274–275. These tests of a sparse exceptional
description, private test randomness, and common batches are finite examples supplied here.
-/

open GeneratorTableCertification Finset
open scoped BigOperators

private def zeroWord : Fin 3 → Bool := fun _ => false
private def G : Vector (Fin 3 → Bool) (2 ^ 1) := .replicate 2 zeroWord
private def T (j : List Bool) (x : Fin 3 → Bool) (c : Fin 8) :=
  decide (j = [] ∧ x = zeroWord ∧ c.val < 7)

-- The empty description accepts seven eighths of table draws versus seven sixty-fourths of
-- uniform-word draws. The two one-bit descriptions always reject, on either distribution.
private theorem adv (j : List Bool) : gap G (T j) = if j = [] then 49 / 64 else 0 := by
  have hc (x : Fin 3 → Bool) : (𝔼 c, if T j x c then (1 : ℝ) else 0) =
      if j = [] ∧ x = zeroWord then 7 / 8 else 0 := by
    by_cases h : j = [] ∧ x = zeroWord
    · have h7 : #{c : Fin 8 | c.val < 7} = 7 := by decide
      norm_num [T, h.1, h.2, expect, NNRat.smul_def, h7]
    · simp [T, ← and_assoc, h, expect]
  rw [gap]; simp_rw [hc]
  by_cases hj : j = [] <;> norm_num [hj, G, expect, NNRat.smul_def, zeroWord]

-- A uniformly selected description has mean absolute gap below the YES cutoff 1/3, even
-- though one listed description has gap strictly above the NO cutoff 2/3.
example : 2 / 3 < |gap G (T [])| ∧
    (|gap G (T [])| + |gap G (T [false])| + |gap G (T [true])|) / 3 < 1 / 3 := by
  norm_num [adv]

-- On a batch with all reference words nonzero the one bad program forces rejection; the
-- verifier uses the same private coin across both calls and across the three descriptions.
example : audit G (descriptions 1) T (1 / 2) (fun _ : Fin 4 => (0, fun _ => true, 0)) =
    (false, 24) ∧ audit G (descriptions 1) T (1 / 2) (fun _ : Fin 4 => (0, zeroWord, 7)) =
    (true, 24) := by
  have h : (fun _ : Fin 3 => true) ≠ zeroWord := by decide
  norm_num [audit, descriptions, verdict, transcript, prepare, T, G, diff, h,
    Fin.getElem_fin, Vector.getElem_ofFn]
