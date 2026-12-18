/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.MonoproticIonization
import Mathlib.Tactic.NormNum

/-! # Tests for the neutral fraction of a monoprotic acid or base -/

open Domains.Biology.Biochemistry.MonoproticIonization

/-- A fixed offset is realized for either protonation case with pKa zero. -/
example (kind : Kind) (d : ℝ) :
    ∃ Ka h HA A C pH pKa : ℝ, 0 < Ka ∧ 0 < h ∧ pH = -Real.logb 10 h ∧
      pKa = -Real.logb 10 Ka ∧ h * A = Ka * HA ∧ HA + A = C ∧ 0 < C ∧
      neutralOffset kind pH pKa = d := by
  let pH : ℝ := match kind with
    | .acid => -d
    | .base => d
  let h : ℝ := 10 ^ (-pH)
  have hh : 0 < h := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨1, h, h, 1, h + 1, pH, 0, one_pos, hh, ?_, ?_, by ring, rfl, by positivity, ?_⟩
  · dsimp [h]
    rw [Real.logb_rpow (by norm_num) (by norm_num), neg_neg]
  · simp
  · cases kind <;> simp [neutralOffset, pH]

private lemma logb_tenth : Real.logb 10 (1 / 10) = -1 := by
  rw [show (1 / 10 : ℝ) = 10 ^ (-1 : ℝ) by norm_num [Real.rpow_neg],
    Real.logb_rpow (by norm_num) (by norm_num)]

private lemma logb_hundredth : Real.logb 10 (1 / 100) = -2 := by
  rw [show (1 / 100 : ℝ) = 10 ^ (-2 : ℝ) by norm_num [Real.rpow_neg],
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- At pH 2 and pKa 1 the acid is on the charged side and the base on the neutral side. -/
example : neutralFraction (-1) = (1 : ℝ) / 11 ∧ neutralFraction 1 = (10 : ℝ) / 11 := by
  have full (kind : Kind) := uncharged_fraction kind (Ka := 1 / 10) (h := 1 / 100)
    (HA := 1) (A := 10) (C := 11) (pH := 2) (pKa := 1) (by norm_num) (by norm_num)
    (by rw [logb_hundredth]; norm_num) (by rw [logb_tenth]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have acid := (full .acid).1.2.symm
  have base := (full .base).1.2.symm
  change neutralFraction ((1 : ℝ) - 2) = 1 / 11 at acid
  change neutralFraction ((2 : ℝ) - 1) = 10 / 11 at base
  rw [show (1 : ℝ) - 2 = -1 by norm_num] at acid
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at base
  exact ⟨acid, base⟩

/-- Both numerical bounds are inclusive at the threshold and fail just below it. -/
example : (10 : ℝ) / 11 ≤ neutralFraction 1 ∧ ¬ ((10 : ℝ) / 11 ≤ neutralFraction (99 / 100)) ∧
    (100 : ℝ) / 101 ≤ neutralFraction 2 ∧ ¬ ((100 : ℝ) / 101 ≤ neutralFraction (199 / 100)) := by
  refine ⟨((neutralFraction_thresholds 1 0).2.1).2 le_rfl, fun h ↦ ?_,
    ((neutralFraction_thresholds 2 0).2.2).2 le_rfl, fun h ↦ ?_⟩
  · have hbad := ((neutralFraction_thresholds (99 / 100) 0).2.1).1 h
    norm_num at hbad
  · have hbad := ((neutralFraction_thresholds (199 / 100) 0).2.2).1 h
    norm_num at hbad

example : neutralFraction 0 = (1 : ℝ) / 2 := (neutralFraction_compare_half 0).2.1.2 rfl
