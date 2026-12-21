/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.UnboundedPolynomialLimits

open Set Filter Topology Bornology Polynomial

private theorem unbounded_ray : ¬ IsBounded (Ici (0 : ℝ)) := fun h => not_bddAbove_Ici 0 h.bddAbove

-- The linear coefficient eventually stops changing, even on just a half-line.
example {p : ℕ → ℝ[X]} {f : ℝ → ℝ}
    (h : TendstoUniformlyOn (fun n => (p n).eval) f atTop (Ici 0)) :
    ∃ N, ∀ n ≥ N, (p n).coeff 1 = (p N).coeff 1 := by
  obtain ⟨N, c, _, hp, _, _⟩ := eventually_eq_add_C_of_uniform_polynomial_limit unbounded_ray h
  exact ⟨N, fun n hn => by rw [hp n hn]; simp⟩

-- The target need only agree with the polynomial on the set itself.
example : ∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n => (p n).eval) abs atTop (Ici 0) := by
  apply (uniform_polynomial_limit_iff_eqOn_unbounded unbounded_ray abs).mpr
  exact ⟨X, fun x hx => by simpa only [eval_X] using abs_of_nonneg hx⟩

example {p : ℕ → ℝ[X]} (h : TendstoUniformlyOn (fun n => (p n).eval) abs atTop (Ici 0)) :
    ∃ q : ℝ[X], q.eval 0 = 0 ∧ q.eval 2 = 2 := by
  obtain ⟨q, hq⟩ := (uniform_polynomial_limit_iff_eqOn_unbounded unbounded_ray abs).mp ⟨p, h⟩
  exact ⟨q, by simpa using (hq (by simp : (0 : ℝ) ∈ Ici 0)).symm,
    by simpa using (hq (by norm_num : (2 : ℝ) ∈ Ici 0)).symm⟩

-- In particular, increasing the degree at every step does not help on the entire line.
example : ¬ TendstoUniformly (fun n : ℕ => ((X : ℝ[X]) ^ n).eval) Real.exp atTop :=
  fun h => not_exists_tendstoUniformly_polynomial_exp ⟨_, h⟩

-- The nonzero imaginary coefficient persists even if its size tends to zero. The inputs
-- to the polynomials are real; no assertion about convergence on the complex plane is needed.
example : ¬ TendstoUniformly (fun (n : ℕ) (x : ℝ) =>
    ((X : ℂ[X]) ^ (n + 1) + C (Complex.I / (n + 1 : ℂ))).eval (x : ℂ))
    (fun x : ℝ => (Real.exp x : ℂ)) atTop :=
  fun h => not_exists_tendstoUniformly_complex_polynomial_exp
    ⟨fun n => X ^ (n + 1) + C (Complex.I / (n + 1 : ℂ)), h⟩
