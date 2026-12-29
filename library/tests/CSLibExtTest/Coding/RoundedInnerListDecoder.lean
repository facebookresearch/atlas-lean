/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.RoundedInnerListDecoder

open Cslib.CodingTheory.RoundedLists Finset

-- Repetition inner code with received 01: radius one admits both symbols, but radius zero
-- admits neither. The outer oracle sees just the one sampled symbol.
private def I (b : Bool) (_ : Fin 2) := b
private def y (_ : Fin 1) (j : Fin 2) := decide (j = 1)
private def E (b : Bool) (_ : Fin 1) := b
private def D (w : Fin 1 → Bool) : Finset Bool := {w 0}
private theorem block_errors (c : Bool) : hammingDist (I c) (y 0) = 1 := by cases c <;> decide
private theorem lists (i : Fin 1) : innerList I (y i) 1 = univ := by
  rw [Fin.eq_zero i]; ext c; simp [innerList, block_errors]

example : prob (rounded (fun i ↦ innerList I (y i) 1) false)
    (fun w ↦ true ∈ trial E I y 1 D w) = 1 / 2 := by
  have h (w : Fin 1 → Bool) : true ∈ trial E I y 1 D w ↔ w 0 = true := by
    simp [trial, D, errors, E, block_errors]
  simp only [funext (fun w ↦ propext (h w)), lists, coord]
  norm_num [PMF.uniformFintype_apply]

example (w : Fin 1 → Bool) : trial E I y 0 D w = ∅ := by
  ext c; norm_num [trial, errors, E, block_errors]

example : prob (rounded (fun _ : Fin 2 ↦ (∅ : Finset Bool)) true) (fun w ↦ w 1 = true) = 1 := by
  rw [coord]; simp [PMF.pure_apply]
