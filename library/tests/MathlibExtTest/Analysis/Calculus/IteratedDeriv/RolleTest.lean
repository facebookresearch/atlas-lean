/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import MathlibExt.Analysis.Calculus.IteratedDeriv.Rolle

/-! # Tests for iterated Rolle's theorem -/

-- Order zero includes the singleton interval.
example : ∃ y ∈ Set.Icc (2 : ℝ) 2, iteratedDeriv 0 (fun x : ℝ => x - 2) y = 0 := by
  exact exists_iteratedDeriv_eq_zero_of_zeros 0 _ (fun _ => 2)
    (fun i j hij => (lt_irrefl i (Subsingleton.elim (α := Fin 1) j i ▸ hij)).elim)
    (fun _ => sub_self _) (fun _ hk => absurd hk (Nat.not_lt_zero _))

-- The three zeros -1, 0 and 1 give a zero of the second derivative.
example : ∃ y ∈ Set.Icc (-1 : ℝ) 1, iteratedDeriv 2 (fun x : ℝ => x ^ 3 - x) y = 0 := by
  let nodes (i : Fin 3) : ℝ := (i.val : ℝ) - 1
  have hmono : StrictMono nodes := by
    intro i j hij
    exact sub_lt_sub_right (by exact_mod_cast (show i.val < j.val from hij)) 1
  have hzero (i : Fin 3) : nodes i ^ 3 - nodes i = 0 := by
    fin_cases i <;> norm_num [nodes]
  have h := exists_iteratedDeriv_eq_zero_of_zeros 2 (fun x : ℝ => x ^ 3 - x) nodes
    hmono hzero (fun k _ =>
      (((contDiff_id.pow 3).sub contDiff_id).continuous_iteratedDeriv k le_top).continuousOn)
  norm_num [nodes] at h
  exact h

-- Repeating an indexed zero fails the strict monotonicity hypothesis.
example : ¬ StrictMono (fun _ : Fin 2 => (0 : ℝ)) := by
  intro h
  have hlt : (0 : ℝ) < 0 := h (show (0 : Fin 2) < 1 by decide)
  exact lt_irrefl _ hlt
