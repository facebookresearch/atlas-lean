/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.BoundedDegreeLimits

open Set Filter Topology Polynomial

-- Repeated sample points are allowed: even with infinitely many indices and degree zero.
example : IsClosed {g : ℕ → ℂ | ∃ p : ℂ[X], p.natDegree ≤ 0 ∧ ∀ i, p.eval 0 = g i} :=
  isClosed_boundedDegree_values (fun _ : ℕ => (0 : ℂ)) 0

-- Degree zero in the uniform limit theorem forces identical endpoint values.
example {p : ℕ → ℂ[X]} {f : ℝ → ℂ} (hd : ∀ n, (p n).natDegree ≤ 0)
    (hu : TendstoUniformlyOn (fun n (x : ℝ) => (p n).eval (x : ℂ)) f atTop (Icc (0 : ℝ) 1)) :
    f 0 = f 1 := by
  obtain ⟨q, hq, he⟩ := exists_polynomial_of_uniformLimit_degree_le (Frequently.of_forall hd)
    fun _ hx => hu.tendsto_at hx
  have h0 := he 0 (by simp)
  have h1 := he 1 (by simp)
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)] at h0 h1
  simp only [eval_C] at h0 h1
  exact h0.symm.trans h1

-- Nonpolynomial approximation requires *eventual* growth past a specified threshold.
example {p : ℕ → ℂ[X]} {f : ℝ → ℂ}
    (hu : TendstoUniformlyOn (fun n (x : ℝ) => (p n).eval (x : ℂ)) f atTop (Icc (0 : ℝ) 1))
    (hn : ¬ ∃ q : ℂ[X], ∀ x ∈ Icc (0 : ℝ) 1, q.eval (x : ℂ) = f x) :
    ∀ᶠ n in atTop, 7 ≤ (p n).natDegree :=
  (tendsto_atTop.mp (tendsto_natDegree_atTop_of_nonpolynomial_uniformLimit
    (fun _ hx => hu.tendsto_at hx) hn)) 7
