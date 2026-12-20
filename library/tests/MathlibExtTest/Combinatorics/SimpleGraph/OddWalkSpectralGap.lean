/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.OddWalkSpectralGap
import Mathlib.Tactic.FinCases

/-! # A triangle contracts; a single edge only swaps coordinates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, Theorem 2.53, p. 38, and §2.5, Problem 2.9(3)–(5),
p. 44. These finite checks illustrate the absolute-gap claim and its bipartite obstruction;
the explicit three- and two-vertex calculations are supplied here. -/

open SimpleGraph Matrix MathlibExt.Combinatorics.SpectralExpander
open MathlibExt.Combinatorics.OddWalkGap

private lemma triangle_nonbip : ¬(⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  intro hb
  have h := hb.chromaticNumber_le
  norm_num at h

example : IsSpectralExpander (⊤ : SimpleGraph (Fin 3)) 2 (71 / 72) := by
  have hreg := (isSpectralExpander_top (V := Fin 3) (by decide)).1
  have h := absolute_gap (⊤ : SimpleGraph (Fin 3)) (d := 2) (by decide) hreg
    connected_top triangle_nonbip
  convert h using 1; norm_num

example : twoStep (⊤ : SimpleGraph (Fin 2)) = ⊥ := by
  ext u v
  change (u ≠ v ∧ ∃ z, u ≠ z ∧ z ≠ v) ↔ False
  revert u v
  decide +kernel

private def signBit : Fin 2 → ℝ := ![1, -1]

private lemma swap_sign : (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ *ᵥ signBit = -signBit := by
  funext i
  fin_cases i <;>
    norm_num [SimpleGraph.adjMatrix_top, mulVec, dotProduct, Fin.sum_univ_two, signBit]

-- Connected and regular do not suffice: the negative mode has unit norm ratio.
example (lam : ℝ) (hlt : lam < 1) : ¬IsSpectralExpander (⊤ : SimpleGraph (Fin 2)) 1 lam := by
  rintro ⟨_, hnonneg, h⟩
  have hv : ∑ i, signBit i = 0 := by norm_num [Fin.sum_univ_two, signBit]
  have hnorm := h signBit hv
  rw [swap_sign] at hnorm
  norm_num [dotProduct, Fin.sum_univ_two, signBit] at hnorm
  rw [abs_of_nonneg hnonneg] at hnorm
  exact (not_lt.mpr hnorm) hlt

-- Two parallel cross edges and one holding count per endpoint: the simple support is bipartite,
-- but the diagonal makes the actual walk nonbipartite. The alternating mode has eigenvalue -1/3.
private def counts : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2

example : IsSpectralBound counts (3 * (71 / 72)) := by
  have sym : counts.IsSymm := by ext i j; simp [counts, eq_comm]
  have row (i : Fin 2) : ∑ j, counts i j = 3 := by
    fin_cases i <;> norm_num [counts, Fin.sum_univ_two]
  have h := weighted_absolute_gap counts (d := 3) (by norm_num) sym
    (fun i j ↦ by simp [counts]; split <;> norm_num) row (⊤ : SimpleGraph (Fin 2)) connected_top
    (fun i j a ↦ by simp [counts, a.ne]) (Or.inr ⟨0, by simp [counts]⟩)
  convert h using 1; norm_num

example : counts *ᵥ signBit = -signBit := by
  funext i
  fin_cases i <;> norm_num [counts, mulVec, dotProduct, Fin.sum_univ_two, signBit]
