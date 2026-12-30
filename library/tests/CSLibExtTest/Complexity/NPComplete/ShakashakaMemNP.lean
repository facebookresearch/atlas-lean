/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ShakashakaMemNP
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Public API tests for Shakashaka -/

open MetaMathlibExt.Complexity.NPComplete.Shakashaka MetaMathlibExt.BitstringEncoding

example : shakashakaDec ∈ Cslib.Complexity.NP := shakashaka_mem_NP

example : shakashakaDec [true] = false := rfl

example : shakashakaDec (bitEncode ([[0], []] : ShakashakaInstance)) = false := by
  simp [shakashakaDec, WellFormed]

example : shakashakaDec (bitEncode ([[7]] : ShakashakaInstance)) = false := by
  simp [shakashakaDec, WellFormed]

-- An isolated clue of one has no marked neighbour.
example : ¬ShakashakaFeasible [[3]] := by
  rintro ⟨s, h, _⟩
  have e := h 0 (by decide) 0 (by decide) (by decide)
  norm_num [cell, Finset.range_one, Finset.filter_singleton] at e

-- The empty board has no component obligations.
example : shakashakaDec (bitEncode ([] : ShakashakaInstance)) = true := by
  simp only [shakashakaDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun _ _ => 0, by simp, ?_⟩
  intro p hp
  simpa [whiteSet] using interior_subset hp

-- Each closed diagonal is shared by the two complementary half-squares.
example (t : Fin 5) : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ whitePart 0 0 t := by
  fin_cases t <;> norm_num [whitePart]

-- Side contact: the midpoint of the common side lies in the white interior.
example : ((1 / 2, 1) : ℝ × ℝ) ∈ interior (whiteSet [[0, 0]] (fun _ _ => 0)) := by
  apply mem_interior_iff_mem_nhds.mpr
  have h : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 2 ∈ nhds ((1 / 2, 1) : ℝ × ℝ) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (by norm_num)
  apply Filter.mem_of_superset h
  rintro ⟨x, y⟩ ⟨⟨hx, hx'⟩, hy, hy'⟩
  by_cases he : y ≤ 1
  · refine ⟨0, by decide, 0, by decide, rfl, ?_⟩
    norm_num [whitePart]
    exact ⟨hx.le, hx'.le, hy.le, he⟩
  · refine ⟨0, by decide, 1, by decide, rfl, ?_⟩
    norm_num [whitePart]
    exact ⟨hx.le, hx'.le, le_of_not_ge he, hy'.le⟩

-- Point contact: the common corner belongs to the closed union but not to its interior.
example : let U := whiteSet [[0, 1], [1, 0]] (fun _ _ => 0)
    ((1, 1) : ℝ × ℝ) ∈ U ∧ ((1, 1) : ℝ × ℝ) ∉ interior U := by
  refine ⟨⟨0, by decide, 0, by decide, rfl, by norm_num [whitePart]⟩, ?_⟩
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hq := hb (show ((1 + ε / 2, 1 - ε / 2) : ℝ × ℝ) ∈ Metric.ball (1, 1) ε by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, abs_lt]
    constructor <;> constructor <;> linarith)
  obtain ⟨r, hr, c, hc, he, hw⟩ := hq
  change r < 2 at hr
  change c < 2 at hc
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
    norm_num [cell] at he <;> norm_num [whitePart] at hw <;> linarith

#print axioms shakashaka_mem_NP
