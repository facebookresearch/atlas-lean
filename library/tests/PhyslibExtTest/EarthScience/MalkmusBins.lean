/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.MalkmusBins
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

/-!
# Single and multiple bins in a Malkmus band

The unbounded tail contributes positive transmitted mass even when it is the only bin.

## i. Overview

A single bin covers the entire positive axis. With cuts at one and two, each finite
endpoint belongs to the bin on its left and the last bin is open at two.

## ii. Key results

The examples expand the transmission identity for one and three bins and check
strict positivity of the transmitted mass in each bin.

## iii. Table of contents

- A. No interior cut
- B. Two interior cuts

## iv. References

- `PhyslibExt.EarthScience.MalkmusBins`
-/

open MeasureTheory Set PhyslibExt.EarthScience.Malkmus

/-! ## A. No interior cut -/

example :
    let B := 4 / Real.pi
    0 < deltaH 3 B 5 (Ioi 0) ∧ deltaH 3 B 5 (Ioi 0) ≤ deltaG 3 B (Ioi 0) ∧
      deltaG 3 B (Ioi 0) * Real.exp (-meanCoefficient 3 B 5 (Ioi 0) * 5) =
        ∫ k in Ioi (0 : ℝ), density 3 B k * Real.exp (-k * 5) := by
  intro B
  let b : Fin (0 + 1) → ℝ := fun _ => 0
  have hB : 0 < B := div_pos (by norm_num) Real.pi_pos
  have hmono : StrictMono b := by
    intro i j hij
    omega
  obtain ⟨hpos, hsum⟩ := transmission_preserved (n := 0) (b := b) (S := 3) (u := 5)
    (by norm_num) hB (by norm_num) rfl hmono
  have htail : bin b 0 = Ioi 0 := by
    change bin b (Fin.last 0) = _
    simp only [bin, Fin.lastCases_last, b]
  have h := hpos 0
  rw [htail] at h
  rw [Fin.sum_univ_one, htail] at hsum
  exact ⟨h.1, h.2, hsum⟩

/-! ## B. Two interior cuts -/

example {S B u : ℝ} (hS : 0 < S) (hB : 0 < B) (hu : 0 < u) :
    let T := fun I => deltaG S B I * Real.exp (-meanCoefficient S B u I * u)
    0 < deltaH S B u (Ioc 0 1) ∧ 0 < deltaH S B u (Ioc 1 2) ∧
      0 < deltaH S B u (Ioi 2) ∧
      T (Ioc 0 1) + T (Ioc 1 2) + T (Ioi 2) =
        ∫ k in Ioi (0 : ℝ), density S B k * Real.exp (-k * u) := by
  intro T
  let b : Fin (2 + 1) → ℝ := fun i => i.val
  have hb : b 0 = 0 := by simp [b]
  have hmono : StrictMono b := by
    intro i j hij
    exact Nat.cast_lt.mpr (show i.val < j.val from hij)
  obtain ⟨hpos, hsum⟩ := transmission_preserved (n := 2) hS hB hu hb hmono
  have h₀ : bin b 0 = Ioc 0 1 := by
    change bin b (0 : Fin 2).castSucc = _
    rw [bin, Fin.lastCases_castSucc]
    norm_num [b]
  have h₁ : bin b 1 = Ioc 1 2 := by
    change bin b (1 : Fin 2).castSucc = _
    rw [bin, Fin.lastCases_castSucc]
    norm_num [b]
  have h₂ : bin b 2 = Ioi 2 := by
    change bin b (Fin.last 2) = _
    rw [bin, Fin.lastCases_last]
    norm_num [b]
  rw [Fin.sum_univ_three, h₀, h₁, h₂] at hsum
  exact ⟨h₀ ▸ (hpos 0).1, h₁ ▸ (hpos 1).1, h₂ ▸ (hpos 2).1, hsum⟩
