/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.InterpolatingApproximation

open Filter Set Topology Polynomial

-- One fixed node gives constant interpolants. The data may vary with the index.
example {u : ℕ → ℝ} {L : ℝ} (h : Tendsto u atTop (𝓝 L)) :
    TendstoUniformlyOn (fun n x =>
      (Lagrange.interpolate Finset.univ (Subtype.val : ({1} : Finset ℝ) → ℝ) (fun _ => u n)).eval x)
      (fun x =>
        (Lagrange.interpolate Finset.univ (Subtype.val : ({1} : Finset ℝ) → ℝ) (fun _ => L)).eval x)
      atTop (Icc (-2 : ℝ) 2) :=
  tendstoUniformlyOn_lagrange_fixed_nodes {1} (fun _ => h) _ _

-- Interpolating a corner function at both endpoints, with exact agreement for every n.
example : ∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (p n).eval x) abs atTop (Icc (-1) 1) ∧
    ∀ n, (p n).eval (-1) = 1 ∧ (p n).eval 1 = 1 := by
  obtain ⟨p, hp, he⟩ := exists_tendstoUniformlyOn_polynomial_interpolating
    (a := -1) (b := 1) continuous_abs.continuousOn {-1, 1}
  exact ⟨p, hp, fun n => ⟨by simpa using he n (-1) (by simp), by simpa using he n 1 (by simp)⟩⟩

-- With no nodes the constraint is vacuous, even on a degenerate interval.
example : ∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (p n).eval x) id atTop (Icc 4 4) := by
  obtain ⟨p, h, _⟩ := exists_tendstoUniformlyOn_polynomial_interpolating
    (a := (4 : ℝ)) (b := 4) continuousOn_id ∅
  exact ⟨p, h⟩

example : ∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (p n).eval x) abs atTop (Icc (-2) 2) ∧
    ∀ n, (p n).eval 0 = 0 :=
  exists_tendstoUniformlyOn_abs_eval_zero (a := 2)
