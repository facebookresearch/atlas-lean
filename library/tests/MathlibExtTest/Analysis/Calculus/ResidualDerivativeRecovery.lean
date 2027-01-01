/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.ResidualDerivativeRecovery
import MathlibExt.Analysis.Calculus.DerivativeLimitRationalDiscontinuities
import Mathlib.Topology.Order.Basic

open Set Filter Metric MathlibExt.DerivativeRecovery
open scoped Topology

-- After first choosing any subsequence, every nonempty open interval still contains a point
-- where a further subsequence recovers the desired derivative.
example {D : Set ℝ} (hD : Dense D) {f df : ℕ → ℝ → ℝ} {F dF : ℝ → ℝ}
    (hf : ∀ n x, HasDerivAt (f n) (df n x) x) (hF : ∀ x, HasDerivAt F (dF x) x)
    (hc : ∀ n, Continuous (df n)) (hC : Continuous dF)
    (hv : ∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n ↦ df (φ (ψ n)) x) atTop (𝓝 (dF x)) := by
  have H := dense_isGdelta_derivative_cluster_set (f := fun n ↦ f (φ n)) hD
    (fun n x ↦ hf (φ n) x) hF (fun n ↦ hc (φ n)) hC (fun x hx ↦ (hv x hx).comp hφ.tendsto_atTop)
  obtain ⟨x, hx, hxab⟩ := H.1.exists_between hab
  exact ⟨x, hxab, (show MapClusterPt (dF x) atTop (fun n ↦ df (φ n) x) from hx).tendsto_subseq⟩

-- If the pointwise derivative limit is continuous everywhere, it must equal F′ everywhere.
example {D : Set ℝ} (hD : Dense D) {f df : ℕ → ℝ → ℝ} {F dF g : ℝ → ℝ}
    (hf : ∀ n x, HasDerivAt (f n) (df n x) x) (hF : ∀ x, HasDerivAt F (dF x) x)
    (hc : ∀ n, Continuous (df n)) (hC : Continuous dF)
    (hv : ∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)))
    (hg : ∀ x, Tendsto (fun n ↦ df n x) atTop (𝓝 (g x))) (cg : Continuous g) : g = dF :=
  funext (fun x ↦ (derivative_limit_agreement hD hf hF hc hC hv hg).2.2 x cg.continuousAt)

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.21(a,c), p. 245. For its rational
-- functions, the derivative of the uniform limit is recovered precisely away from the origin.
example : let f (n : ℕ) (x : ℝ) := x / (1 + ((n : ℝ) * x) ^ 2)
    TendstoUniformly f (fun _ ↦ 0) atTop ∧
      ∀ x, MapClusterPt 0 atTop (fun n ↦ deriv (f n) x) ↔ x ≠ 0 := by
  refine ⟨Real.tendstoUniformly_div_one_add_sq, fun x ↦ ?_⟩
  have hl := Real.abs_deriv_le_one_and_tendsto_deriv.2.1 x
  by_cases hx : x = 0
  · subst x
    constructor
    · intro h
      obtain ⟨φ, hφ, hz⟩ := h.tendsto_subseq
      have bad := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hz
      norm_num at bad
    · exact fun h ↦ (h rfl).elim
  · simpa only [ite_eq_right hx] using
      (show MapClusterPt (if x = 0 then (1 : ℝ) else 0) atTop _ ↔ x ≠ 0 from
        ⟨fun _ ↦ hx, fun _ ↦ hl.mapClusterPt⟩)

-- In the complex example, no derivative subsequence converges to zero at even one point.
example : ∃ f : ℕ → ℝ → ℂ, TendstoUniformly f (fun _ ↦ 0) atTop ∧
    ∀ x : ℝ, ¬MapClusterPt 0 atTop (fun n ↦ deriv (f n) x) := by
  obtain ⟨f, _, hu, hd⟩ := exists_uniformly_null_complex_unit_speed
  refine ⟨f, hu, fun x hx ↦ ?_⟩
  obtain ⟨φ, _, he⟩ := hx.tendsto_subseq
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp he 1 zero_lt_one).exists
  simp only [Function.comp_apply, dist_zero_right, hd, lt_self_iff_false] at hn
