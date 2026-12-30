/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.ResidueChoice
import Mathlib.Tactic

open Finset Real MathlibExt.NumberTheory.GapCover

-- Both shifts give the same residue modulo the only step.
example : ∃ a : Draw {5}, avoids a {23} ≤ exp (-1) := by
  have hs : BoxShape {5} {23} 2 2 23 := by constructor <;> norm_num [primorial_two]
  let v := fun (_ n : ℕ) => if n ∈ ({13, 23} : Finset ℕ) then (1 : ℝ) / 2 else 0
  have hv : ∀ p n, 0 ≤ v p n := by intros; unfold v; split <;> norm_num
  have hm : ∀ p ∈ ({5} : Finset ℕ), ∑ n ∈ Icc 1 23, v p n ≤ 1 := by
    intro p _
    unfold v
    rw [← sum_filter, show {n ∈ Icc 1 23 | n ∈ ({13, 23} : Finset ℕ)} = {13, 23} by decide]
    norm_num
  have he := choose_residues hs hv hm (fun _ => 1) (by simp)
  norm_num [score, v, Fin.sum_univ_succ, offsets, primorial_two] at he
  exact he
