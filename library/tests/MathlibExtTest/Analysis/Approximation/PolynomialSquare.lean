/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.PolynomialSquare

open Set Filter Topology Polynomial Real

-- The identity is approximable on the nonnegative half, but not on the whole interval.
example : ∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (p n).eval (x ^ 2)) id atTop (Icc 0 1) :=
  exists_tendstoUniformlyOn_polynomial_sq_Icc continuousOn_id

example : ∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (p n).eval (x ^ 2)) abs atTop
    (Icc (-1) 1) :=
  (exists_tendstoUniformlyOn_polynomial_sq_iff_even continuous_abs.continuousOn).mpr
    (fun _ _ => abs_neg _)

-- Any such uniform limit has equal endpoint values.
example {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) (p : ℕ → ℝ[X])
    (hp : TendstoUniformlyOn (fun n x => (p n).eval (x ^ 2)) f atTop (Icc (-1) 1)) :
    f (-1) = f 1 := (exists_tendstoUniformlyOn_polynomial_sq_iff_even hf).mp ⟨p, hp⟩ 1 (by simp)

example (p : ℕ → ℝ[X]) : ¬ TendstoUniformlyOn (fun n x => (p n).eval (x ^ 2)) id atTop
    (Icc (-1) 1) := fun h => not_exists_tendstoUniformlyOn_polynomial_sq_id ⟨p, h⟩

-- A hypothetical polynomial separating each pair would give exactly the forbidden family.
example : ¬ ∀ x y : Icc (-1 : ℝ) 1, x ≠ y → ∃ p : ℝ[X], p.eval (x.1 ^ 2) ≠ p.eval (y.1 ^ 2) := by
  intro h
  apply not_separatesPoints_polynomial_sq
  intro x y hxy
  obtain ⟨p, hp⟩ := h x y hxy
  exact ⟨_, ⟨p, rfl⟩, hp⟩
