/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.MeshInequality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.PrimeClosure
open scoped FourierTransform

-- One residue class and drift at most one, including zero.
example (β : ℝ) (hβ : |β| ≤ 1) :
    ‖(𝐞 β : ℂ)‖ ≤ Real.sqrt (64 / (1 + |β|)) + Real.pi * |β| := by
  let u : ℕ → Fin 4 := fun _ => 3
  have hu : ∀ x ∈ ({1} : Finset ℕ), (x : ℝ) ≤ 1 ∧
      |(x : ℝ) - 1 * ((u x).val : ℝ) / (4 : ℕ)| ≤ 1 / (4 : ℕ) := by
    norm_num [u]
  have hf : ∀ i r, (∑ x ∈ ({1} : Finset ℕ) with (u x, (x : ZMod 1)) = (i, r),
      ‖(1 : ℂ)‖) ≤ (1 : ℝ) := by
    intro i r
    simp only [sum_filter, sum_singleton, norm_one]
    split <;> norm_num
  have h := mesh_bound {1} {1} (fun _ => 1) (fun _ => 1) u u ZMod.stdAddChar
    (ZMod.isPrimitive_stdAddChar 1) (β := β) (P := 1) (M := 1) zero_lt_one zero_lt_one
    (by push_cast; simp only [mul_one]; linarith) hu hu hf hf
  norm_num [norm_mul] at h ⊢
  linarith
