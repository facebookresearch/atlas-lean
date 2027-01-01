/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.ReducedPressure
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Tests for the fixed-domain pressure problem
-/

namespace DomainsTest.Biology.Physiology.ReducedPressure

open Filter Metric
open scoped Topology

local notation "Point" => EuclideanSpace ℝ (Fin 3)

variable {Ω interface : Set Point} {n : Point → Point} {ρ : ℝ}
  {d g : ℝ → Point → Point} {p : ℝ → Point → ℝ}

-- Both derivatives in the coordinate trace are genuine at interior points.
example (h : Pressure.classical Ω interface n ρ d g p) (t : ℝ) {x : Point} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (p t) x ∧ DifferentiableAt ℝ (fderiv ℝ (p t)) x ∧
      ∑ i : Fin 3, iteratedFDeriv ℝ 2 (p t) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = 0 := by
  obtain ⟨hΩ, _, _, _, ht⟩ := h
  obtain ⟨_, hc, hΔ, _⟩ := ht t
  have h2 := hc.contDiffAt (hΩ.mem_nhds hx)
  refine ⟨h2.differentiableAt (by decide),
    (h2.fderiv_right (m := 1) (by decide)).differentiableAt_one, ?_⟩
  simpa only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (p t)
    (EuclideanSpace.basisFun (Fin 3) ℝ), EuclideanSpace.basisFun_apply, neg_eq_zero] using hΔ x hx

-- Uniqueness concerns all derivatives on the closure, not just those giving the right flux.
example (h : Pressure.classical Ω interface n ρ d g p) (t : ℝ) {x : Point} (hx : x ∈ interface) :
    DifferentiableAt ℝ (fun s => d s x) t ∧ DifferentiableAt ℝ (deriv (fun s => d s x)) t ∧
    (∃! L : Point →L[ℝ] ℝ, HasFDerivWithinAt (p t) L (closure Ω) x) ∧
    ∀ L : Point →L[ℝ] ℝ, HasFDerivWithinAt (p t) L (closure Ω) x →
      L (n x) = -ρ * inner ℝ (deriv (deriv (fun s => d s x)) t) (n x) := by
  obtain ⟨_, _, _, _, ht⟩ := h
  obtain ⟨_, _, _, hInterface, _⟩ := ht t
  obtain ⟨v, a, hv, ha, L, hL, huniq, hn⟩ := hInterface x hx
  refine ⟨hv.differentiableAt, ha.differentiableAt, ⟨L, hL, huniq⟩, ?_⟩
  intro M hM
  rw [huniq M hM, ha.deriv, hn]

-- A tangential perturbation on the traction boundary does not change the solution.
example (h : Pressure.classical Ω interface n ρ d g p) (u : ℝ → Point → Point)
    (hu : ∀ t, ∀ x ∈ frontier Ω \ interface, inner ℝ (u t x) (n x) = 0) :
    Pressure.classical Ω interface n ρ d (fun t x => g t x + u t x) p := by
  obtain ⟨hΩ, hi, hn, hρ, ht⟩ := h
  refine ⟨hΩ, hi, hn, hρ, fun t => ?_⟩
  obtain ⟨hc, h2, hΔ, hInterface, hg⟩ := ht t
  refine ⟨hc, h2, hΔ, hInterface, fun x hx => ?_⟩
  rw [inner_add_left, hu t x hx, add_zero, hg x hx]

-- On the unit ball the radial normal and traction give pressure −1 for any interface patch.
example (hi : interface ⊆ frontier (ball (0 : Point) 1)) :
    Pressure.classical (ball 0 1) interface id 1 (fun _ _ => 0) (fun _ x => x)
      (fun _ _ => -1) := by
  have hn : ∀ x ∈ frontier (ball (0 : Point) 1), ‖x‖ = 1 := by
    rw [frontier_ball _ one_ne_zero]
    exact fun _ hx => mem_sphere_zero_iff_norm.mp hx
  refine ⟨isOpen_ball, hi, ?_, zero_lt_one, fun t => ?_⟩
  · intro x hx
    refine ⟨hn x hx, fun y => ‖y‖ ^ 2 - 1, 2, zero_lt_two, by simp [hn x hx], ?_, ?_⟩
    · simpa only [id_eq, two_smul] using
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1 : ℝ)
    · refine Eventually.of_forall fun y => ?_
      rw [mem_ball, dist_zero_right, sub_neg]
      exact (sq_lt_one_iff₀ (norm_nonneg y)).symm
  refine ⟨continuousOn_const, contDiffOn_const, ?_, ?_, ?_⟩
  · intro x _
    simp
  · intro x hx
    refine ⟨0, 0, hasDerivAt_const _ _, ?_, 0, hasFDerivWithinAt_const _ _ _, ?_, ?_⟩
    · rw [deriv_const']
      exact hasDerivAt_const _ _
    · have hd : UniqueDiffOn ℝ (closure (ball (0 : Point) 1)) := by
        rw [closure_ball _ one_ne_zero]
        apply uniqueDiffOn_convex (convex_closedBall _ _)
        rw [interior_closedBall _ one_ne_zero]
        exact ⟨0, mem_ball_self zero_lt_one⟩
      exact fun _ hM => hd.eq (frontier_subset_closure (hi hx)) hM (hasFDerivWithinAt_const _ _ _)
    · simp
  · intro x hx
    simp [hn x hx.1]

-- Reversing the normal fails even if the pressure sign is reversed to match the traction.
example : ¬ Pressure.classical (ball (0 : Point) 1) ∅ (fun x => -x) 1 (fun _ _ => 0)
    (fun _ x => x) (fun _ _ => 1) := by
  intro h
  let x := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hx : ‖x‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have hx' : x ∈ frontier (ball (0 : Point) 1) := by
    rwa [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]
  obtain ⟨_, r, c, hc, hr, hd, hside⟩ := h.2.2.1 x hx'
  have hout : Tendsto (fun t : ℝ => x + t • x) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ => x + t • x) := by fun_prop
    simpa using hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))
      (s := Set.Ioi 0))
  have hpos : 0 ≤ (c • innerSL ℝ (-x)) x := by
    apply ge_of_tendsto (hd.hasLineDerivAt x).tendsto_slope_zero_right
    filter_upwards [hout.eventually hside, self_mem_nhdsWithin] with t ht ht'
    have ht0 : 0 < t := ht'
    have he : x + t • x ∉ ball (0 : Point) 1 := by
      have hxt : x + t • x = (1 + t) • x := by rw [add_smul, one_smul]
      rw [mem_ball, dist_zero_right, hxt, norm_smul, hx, mul_one,
        Real.norm_of_nonneg (add_nonneg zero_le_one ht0.le)]
      exact not_lt.mpr (le_add_of_nonneg_right ht0.le)
    rw [hr, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht0.le) (not_lt.mp (mt ht.mpr he))
  simp [innerSL_apply_apply, hx, hc.not_ge] at hpos

end DomainsTest.Biology.Physiology.ReducedPressure
