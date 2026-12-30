/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.ShiftedWeights
import Mathlib.Tactic

open Finset Real MathlibExt.NumberTheory.GapCover

private def r (_ : Unit) := 1009

private instance (i : Unit) : Fact (r i).Prime := ⟨by norm_num [r]⟩

private lemma data : ShiftData r 1009 (fun _ : Fin 1 => 2) where
  pos := by decide
  cutoff := by decide
  inj := fun _ _ _ => Subsingleton.elim ..
  upper _ := le_rfl
  large _ := by norm_num [r]
  decay _ := by
    have h : √(1009 : ℝ) ≤ 32 := by rw [sqrt_le_iff]; norm_num
    norm_num [r]
    field_simp
    linarith
  small := by norm_num [r]
  distinct _ := fun _ _ _ => Subsingleton.elim ..

example (p n : ℕ) :
    |shiftRow r 1009 (fun _ : Fin 1 => 2) (fun _ => {0}) p n| ≤ (1009 : ℝ) ^ 2 := by
  simpa using abs_shiftRow_le data (fun _ => {0}) p n

-- With one active index on both sides, the distinguished load is doubled.
example : shiftMass r {0} (fun _ => (univ : Finset (Fin 1))) (fun _ => univ) =
    exp (2 / 1009) := by
  norm_num [shiftMass, shiftLoad, r, Fin.sum_univ_succ]
