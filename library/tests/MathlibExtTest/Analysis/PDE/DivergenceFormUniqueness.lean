/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.Calculus
import MathlibExt.Analysis.PDE.DivergenceFormUniqueness

/-!
# Tests for uniqueness in divergence form

With the flux `J = ∇u` the theorems are the uniqueness statements for harmonic functions, checked
here on the unit ball of `ℝⁿ`: a harmonic function with zero normal derivative is constant, in the
classical and in the weak sense, and one with zero boundary values is zero. In dimension `0` the
Dirichlet statement fails, so its hypothesis `0 < n` is needed.
-/

namespace MathlibExtTest.Analysis.PDE.DivergenceFormUniqueness

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.PDE.DivergenceFormUniqueness

variable {n : ℕ}

private theorem coercive_self (v : E n) : 1 * ‖v‖ ^ 2 ≤ ⟪v, v⟫ := by
  rw [one_mul, real_inner_self_eq_norm_sq]

-- `|x|² - 1` is a defining function of the unit ball, with differential `2 ⟪p, ·⟫` at `p`.
private theorem ball_boundary (p : E n) (hp : p ∈ frontier (ball (0 : E n) 1)) :
    ContDiffAt ℝ 1 (fun x : E n => ‖x‖ ^ 2 - 1) p ∧ fderiv ℝ (fun x : E n => ‖x‖ ^ 2 - 1) p ≠ 0 ∧
      (∀ᶠ x in 𝓝 p, x ∈ ball (0 : E n) 1 ↔ ‖x‖ ^ 2 - 1 < 0) ∧
      ∀ v, fderiv ℝ (fun x : E n => ‖x‖ ^ 2 - 1) p v = 2 * ⟪p, v⟫ := by
  rw [frontier_ball (0 : E n) one_ne_zero, mem_sphere_zero_iff_norm] at hp
  have hd (v : E n) : fderiv ℝ (fun x : E n => ‖x‖ ^ 2 - 1) p v = 2 * ⟪p, v⟫ := by
    rw [((hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const 1).fderiv]
    simp
  refine ⟨((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt, fun h => ?_,
    .of_forall fun x => ?_, hd⟩
  · have h1 := hd p
    rw [h, real_inner_self_eq_norm_sq, hp] at h1
    norm_num at h1
  · rw [mem_ball_zero_iff, sub_neg, sq_lt_one_iff₀ (norm_nonneg x)]

-- Weak Neumann problem for the Laplacian.
example {u : E n → ℝ} {G : E n → E n} (hu : MemLp u 2 (volume.restrict (ball 0 1)))
    (hG : MemLp G 2 (volume.restrict (ball 0 1)))
    (hw : ∀ i, IsWeakPartialDerivOn (ball 0 1) i u fun x => G x i)
    (h0 : ∀ φ, IsTestFunctionOn univ φ → ∫ x in ball 0 1, ⟪G x, gradient φ x⟫ = 0) :
    ∃ k : ℝ, ∀ᵐ x ∂volume.restrict (ball 0 1), u x = k :=
  (ae_const_of_weak_neumann isOpen_ball isBounded_ball (convex_ball _ _).isPreconnected
    (fun p hp => ⟨_, (ball_boundary p hp).1, (ball_boundary p hp).2.1, (ball_boundary p hp).2.2.1⟩)
    one_pos hu hG hG hw h0 (.of_forall fun x => coercive_self (G x))).2

-- Weak Dirichlet problem for the Laplacian.
example (hn : 0 < n) {u : E n → ℝ} {G : E n → E n} (hu : MemH10On (ball 0 1) u)
    (hG : MemLp G 2 (volume.restrict (ball 0 1)))
    (hw : ∀ i, IsWeakPartialDerivOn (ball 0 1) i u fun x => G x i)
    (h0 : ∀ φ, IsTestFunctionOn (ball 0 1) φ → ∫ x in ball 0 1, ⟪G x, gradient φ x⟫ = 0) :
    u =ᵐ[volume.restrict (ball 0 1)] 0 :=
  (ae_zero_of_weak_dirichlet hn isOpen_ball isBounded_ball one_pos hu hG hG hw h0
    (.of_forall fun x => coercive_self (G x))).2

-- Classical Neumann problem for the Laplacian: `⟪∇u(p), p⟫ = 0` on the unit sphere.
example {u : E n → ℝ} (hu : ContinuousOn u (closure (ball 0 1)))
    (hud : DifferentiableOn ℝ u (ball 0 1)) (hg : ContinuousOn (gradient u) (closure (ball 0 1)))
    (hgd : DifferentiableOn ℝ (gradient u) (ball 0 1))
    (hharm : ∀ x ∈ ball (0 : E n) 1,
      ∑ i, fderiv ℝ (gradient u) x (EuclideanSpace.single i 1) i = 0)
    (hnormal : ∀ p ∈ frontier (ball (0 : E n) 1), ⟪p, gradient u p⟫ = 0) :
    ∃ k : ℝ, ∀ x ∈ ball (0 : E n) 1, u x = k :=
  const_of_classical_neumann isOpen_ball isBounded_ball (convex_ball _ _).isPreconnected one_pos
    (fun p hp => ⟨_, (ball_boundary p hp).1, (ball_boundary p hp).2.1, (ball_boundary p hp).2.2.1,
      by rw [(ball_boundary p hp).2.2.2, hnormal p hp, mul_zero]⟩)
    hu hud hg hgd hharm fun _ _ => coercive_self _

-- Classical Dirichlet problem for the Laplacian.
example (hn : 0 < n) {u : E n → ℝ} (hu : ContinuousOn u (closure (ball 0 1)))
    (hu0 : ∀ p ∈ frontier (ball (0 : E n) 1), u p = 0) (hud : DifferentiableOn ℝ u (ball 0 1))
    (hgd : DifferentiableOn ℝ (gradient u) (ball 0 1))
    (hharm : ∀ x ∈ ball (0 : E n) 1,
      ∑ i, fderiv ℝ (gradient u) x (EuclideanSpace.single i 1) i = 0) :
    ∀ x ∈ ball (0 : E n) 1, u x = 0 :=
  zero_of_classical_dirichlet hn isOpen_ball isBounded_ball one_pos hu hu0 hud hgd hharm
    fun _ _ => coercive_self _

-- On `ℝ⁰`, a point without boundary, the constant `1` satisfies every other hypothesis with
-- `J = 0`, but it is not `0`.
example : (univ : Set (E 0)).Nonempty ∧ Bornology.IsBounded (univ : Set (E 0)) ∧
    frontier (univ : Set (E 0)) = ∅ ∧
    (∀ x : E 0, ∑ i, fderiv ℝ (fun _ : E 0 => (0 : E 0)) x (EuclideanSpace.single i 1) i = 0) ∧
    (∀ x : E 0, 1 * ‖gradient (fun _ : E 0 => (1 : ℝ)) x‖ ^ 2 ≤
      ⟪(0 : E 0), gradient (fun _ : E 0 => (1 : ℝ)) x⟫) :=
  ⟨univ_nonempty, finite_univ.isBounded, frontier_univ, fun _ => by simp,
    fun _ => by simp [gradient_fun_const]⟩

end MathlibExtTest.Analysis.PDE.DivergenceFormUniqueness
