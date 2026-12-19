/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ConstantWeightPacking
import Mathlib.Tactic.NormNum

/-! # Odd-weight and strict-separation checks -/

open Finset MathlibExt.Combinatorics.Coding.ConstantWeightPacking

-- With 56 weight-three supports and ambient radius-one volume 9, at least seven survive.
example : ∃ C : Finset (Finset (Fin 8)), (∀ s ∈ C, s.card = 3) ∧
    (C : Set (Finset (Fin 8))).Pairwise (fun s t ↦ 1 < supportDist s t) ∧ 7 ≤ C.card := by
  obtain ⟨C, hw, hd, h⟩ := exists_packing 8 3 1
  have hb : (∑ j ∈ range (1+1), Nat.choose 8 j) = 9 := by decide
  rw [hb, show Nat.choose 8 3 = 56 by decide] at h
  exact ⟨C, hw, hd, by omega⟩

-- Two genuine weight-three supports differ in two coordinates. Their distance exceeds the
-- real radius 3/2, but does not exceed its ceiling.
private def s : Finset (Fin 8) := {0, 1, 2}
private def t : Finset (Fin 8) := {0, 1, 3}
example : s.card = 3 ∧ t.card = 3 ∧ supportDist s t = 2 := by decide
example : (3 : ℝ)/2 < supportDist s t ∧ ¬ (2 < supportDist s t) := by
  rw [show supportDist s t = 2 by decide]; norm_num

example : ∃ C : Finset (Finset (Fin 8)), (∀ s ∈ C, s.card = 3) ∧
    (C : Set (Finset (Fin 8))).Pairwise (fun s t ↦ (3:ℝ)/2 < supportDist s t) ∧
    (3:ℝ)/2 * Real.log (8 / (2 * Real.exp 1 * 3)) ≤ Real.log C.card :=
  exists_log_packing (by decide : 0 < 3) (by decide : 3 ≤ 8)
