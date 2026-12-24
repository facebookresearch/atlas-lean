/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.UniformContiguityEntropy

open InformationTheory Real Filter Finset
open scoped Topology

-- Uniformly bounded likelihood ratios suffice, even if they do not approach one.
example {X : Type*} [Fintype X] [Nonempty X] (p : (n : ℕ) → (Fin n → X) → ℝ)
    (hp : ∀ n x, 0 ≤ p n x) (pn : ∀ n, ∑ x, p n x = 1)
    (C : ℝ) (bd : ∀ n x, p n x ≤ C / (Fintype.card X : ℝ)^n) :
    Tendsto (fun n => (∑ x, -p n x * log (p n x)) / (n : ℝ)) atTop (𝓝 (log (Fintype.card X))) := by
  apply uniform_contiguity_entropy p hp pn
  intro S h
  have upper n := sum_le_sum (s := S n) fun x _ => bd n x
  simp only [sum_const, nsmul_eq_mul] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0 : ℝ)) tendsto_const_nhds
    (by simpa using h.const_mul C) (fun n => sum_nonneg fun x _ => hp n x)
  intro n; convert upper n using 1; ring
