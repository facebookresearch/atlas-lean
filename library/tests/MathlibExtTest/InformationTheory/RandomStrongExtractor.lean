/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomStrongExtractor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open InformationTheory.RandomStrongExtractor MeasureTheory Finset

-- This joint test accepts every output at seed zero but only output zero at seed one.
-- The two Bernoulli means are 1 and 1/2, NOT equal. For input zero, the probability of
-- reaching a row average of one (an excess of 1/4) is exactly eight full tables out of sixteen.
private def T : Finset (Fin 2 × Fin 2) := univ.filter fun z ↦ z.1 = 0 ∨ z.2 = 0
example : T.card = 3 ∧ (randomTable 2 2 2).real {F | (1 : ℝ) ≤ row F T 0} = 1 / 2 := by
  refine ⟨by decide, ?_⟩
  let B := (univ : Finset (Fin 2 × Fin 2 → Fin 2)).filter (fun F ↦ F (0, 1) = 0)
  have he : {F | (1 : ℝ) ≤ row F T 0} = (B : Set (Fin 2 × Fin 2 → Fin 2)) := by
    ext F; change 1 ≤ row F T 0 ↔ F ∈ B
    simp only [row, Fin.sum_univ_two]
    by_cases h : F (0, 1) = 0 <;> norm_num [T, B, h]
  rw [he, table_count, show B.card = 8 by decide]; norm_num

-- Echoing the seed gives a uniform marginal output, but a diagonal test detects its
-- perfect correlation with the seed, even when cap 1/2 forces the input law to be uniform.
example : ¬Strong (fun z : Fin 2 × Fin 2 ↦ z.2) 2 (1 / 4) := by
  intro h
  let diag := (univ : Finset (Fin 2 × Fin 2)).filter fun z ↦ z.1 = z.2
  have hh := (strong_iff_flat (by decide) (by decide) _ _).mp h univ (by decide) diag
  rw [show diag.card = 2 by decide] at hh; norm_num [row, diag, Fin.sum_univ_two] at hh

-- Eight input bits, six bits of min-entropy, target 1/4: two output bits and six seed bits.
example : ∃ F : Fin 256 × Fin 64 → Fin 4, Strong F 64 (1 / 4) := by
  have h := dyadic 8 6 2 2 (by decide) (by decide)
  norm_num [show Nat.clog 2 (8 - 6 + 2) = 2 by decide] at h; exact h
