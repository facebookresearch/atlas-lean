/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Extending norm bounds from a spherical net

The Euclidean norm determines the sphere and the distance to the net. A separate
real seminorm with trivial kernel represents the norm being estimated.
-/

public section

namespace MathlibExt.Geometry.Convex

open Metric NormedSpace

/-- **Extending norm bounds from a spherical net.** Let $k \ge 1$ and let $p$ be any
norm on $\mathbb R^k$. Suppose $0 < \delta < 1$, $M > 0$ and $\gamma > 0$. Let $N$ be
a finite subset of the Euclidean unit sphere such that every unit vector lies at
Euclidean distance at most $\delta$ from some point of $N$. If
$M(1-\gamma) \le p(\psi) \le M(1+\gamma)$ for every $\psi \in N$, then every
Euclidean unit vector $\theta$ satisfies
$$
\frac{M(1-\gamma-2\delta)}{1-\delta} \le p(\theta) \le \frac{M(1+\gamma)}{1-\delta}.
$$

The norm is represented by a seminorm vanishing only at zero. Definiteness and
the positivity of $M$ and $\gamma$ specify the setting of the estimate. Only the
seminorm properties and the two bounds at the centers are needed from these data.
The coverage condition suffices without using the unit lengths of the centers,
and $\theta$ witnesses that the sphere is nonempty independently of $k \ge 1$.

Source: [Keith Ball, *An Elementary Introduction to Modern Convex Geometry*
(Lecture 9, Lemma 9.2 and proof, p. 49)][ball1997elementary] (not read; unverified).

Source: [The mathlib Community, *Mathlib* (v4.36.0, continuity of the identity,
`LinearMap.continuous_of_finiteDimensional`, Mathlib/Topology/Algebra/Module/FiniteDimension.lean,
lines 287–289)][mathlib4v436] (not read; unverified). -/
theorem norm_bounds_of_spherical_net {k : ℕ} (_hk : 1 ≤ k)
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin k))) (_hdef : ∀ x, p x = 0 → x = 0)
    {δ M γ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (_hM : 0 < M) (_hγ : 0 < γ)
    (N : Finset (EuclideanSpace ℝ (Fin k))) (_hunit : ∀ ψ ∈ N, ‖ψ‖ = 1)
    (hnet : ∀ x, ‖x‖ = 1 → ∃ ψ ∈ N, dist x ψ ≤ δ)
    (hbounds : ∀ ψ ∈ N, M * (1 - γ) ≤ p ψ ∧ p ψ ≤ M * (1 + γ))
    (θ : EuclideanSpace ℝ (Fin k)) (hθ : ‖θ‖ = 1) :
    M * (1 - γ - 2 * δ) / (1 - δ) ≤ p θ ∧ p θ ≤ M * (1 + γ) / (1 - δ) := by
  have hp : Continuous p := continuousOn_univ.mp (p.convexOn.continuousOn isOpen_univ)
  have hmem : θ ∈ sphere 0 1 := mem_sphere_zero_iff_norm.mpr hθ
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere 0 1).exists_isMaxOn ⟨θ, hmem⟩ hp.continuousOn
  have bound (z : EuclideanSpace ℝ (Fin k)) : p z ≤ ‖z‖ * p u := by
    by_cases hz : z = 0
    · simp [hz]
    have hnorm : normalize z ∈ sphere 0 1 := mem_sphere_zero_iff_norm.mpr (norm_normalize hz)
    calc
      p z = p (‖z‖ • normalize z) := by rw [norm_smul_normalize]
      _ = ‖z‖ * p (normalize z) := by rw [map_smul_eq_mul, Real.norm_of_nonneg (norm_nonneg z)]
      _ ≤ ‖z‖ * p u := mul_le_mul_of_nonneg_left (hmax hnorm) (norm_nonneg z)
  have err (x y : EuclideanSpace ℝ (Fin k)) (hxy : dist x y ≤ δ) :
      p x - p y ≤ δ * p u := by
    rw [dist_eq_norm] at hxy
    exact (le_abs_self _).trans <| (abs_sub_map_le_sub p x y).trans <|
      (bound (x - y)).trans (mul_le_mul_of_nonneg_right hxy (apply_nonneg p u))
  obtain ⟨v, hv, huv⟩ := hnet u (mem_sphere_zero_iff_norm.mp hu)
  have upper : p u * (1 - δ) ≤ M * (1 + γ) := by
    linarith only [err u v huv, (hbounds v hv).2]
  have hpos := sub_pos.mpr hδ₁
  refine ⟨(div_le_iff₀ hpos).mpr ?_, (hmax hmem).trans ((le_div_iff₀ hpos).mpr upper)⟩
  obtain ⟨w, hw, hθw⟩ := hnet θ hθ
  have lower : M * (1 - γ) ≤ p θ + δ * p u := by
    linarith only [(hbounds w hw).1, err w θ (by rwa [dist_comm])]
  linarith only [mul_le_mul_of_nonneg_right lower hpos.le,
    mul_le_mul_of_nonneg_left upper hδ.le]

end MathlibExt.Geometry.Convex
