/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.CoordinateConnection
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Constructing the connection from a metric

In finite dimensions the smooth field of positive definite bilinear
forms has a smooth inverse. Use it to raise the last index in the
formula for the connection on constant fields.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous bilinear form on a finite-dimensional real normed
space, strictly positive on nonzero vectors, is invertible as a map
from the space to its dual. -/
public theorem invertible_of_pos {b : (V →L[ℝ] V →L[ℝ] ℝ)} (hp : ∀ v, v ≠ 0 → 0 < b v v) :
    b.IsInvertible := by
  have hi : Function.Injective b := by
    intro u v huv
    by_contra e
    have h := hp (u - v) (sub_ne_zero.mpr e)
    rw [map_sub b, huv, sub_self, zero_apply] at h
    exact lt_irrefl _ h
  have hd : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq, Subspace.dual_finrank_eq]
  exact ⟨(LinearMap.linearEquivOfInjective b.toLinearMap hi hd).toContinuousLinearEquiv, rfl⟩

variable {g : V → V →L[ℝ] V →L[ℝ] ℝ}

/-- A smooth positive definite field on a finite-dimensional real normed
space has a smooth inverse by `ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`. -/
public theorem smooth_inverse (hg : ContDiff ℝ ∞ g) (hp : ∀ x v, v ≠ 0 → 0 < g x v v) :
    ContDiff ℝ ∞ (fun x : V => (g x).inverse) := by
  let := FiniteDimensional.completeSpace ℝ V
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (invertible_of_pos (hp x)).contDiffAt_map_inverse.comp x hg.contDiffAt

private noncomputable def halfSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : V →L[ℝ] E) : V →L[ℝ] E := (1 / 2 : ℝ) • (a + b - c)

private noncomputable def lowered (b : V →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) : V →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
  let c : V →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) := b.flip
  let d : V →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp c
  halfSum (V := V) (E := V →L[ℝ] V →L[ℝ] ℝ) b c d

omit [FiniteDimensional ℝ V] in
private theorem lowered_apply (b : V →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) (u v w : V) :
    lowered b u v w = (b u v w + b v u w - b w u v) / 2 := by
  change (1 / 2 : ℝ) * (b u v w + b v u w - b w u v) = _
  ring

private noncomputable def coefficients (g : V → (V →L[ℝ] V →L[ℝ] ℝ)) (x : V) : V →L[ℝ] V →L[ℝ] V :=
  ((g x).inverse.postcomp V).comp (lowered (fderiv ℝ g x))

private theorem smooth_coefficients (hg : ContDiff ℝ ∞ g)
    (hp : ∀ x v, v ≠ 0 → 0 < g x v v) : ContDiff ℝ ∞ (coefficients g) := by
  refine contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun v => ?_
  change ContDiff ℝ ∞ (fun x => (g x).inverse (lowered (fderiv ℝ g x) u v))
  apply (smooth_inverse hg hp).clm_apply
  refine contDiff_clm_apply_iff.mpr fun w => ?_
  simp_rw [lowered_apply]
  have hd := hg.fderiv_right (m := ∞) (by simp)
  fun_prop

omit [FiniteDimensional ℝ V] in
private theorem derivative_symm (hg : ContDiff ℝ ∞ g)
    (hs : ∀ x u v, g x u v = g x v u) (x u v w : V) :
    fderiv ℝ g x u v w = fderiv ℝ g x u w v := by
  have h (a b : V) : fderiv ℝ (fun y => g y a b) x u = fderiv ℝ g x u a b := by
    have hd := (hg.differentiable (by simp) x).hasFDerivAt
    rw [((hd.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).fderiv]
    simp
  rw [← h, ← h w, show (fun y => g y v w) = fun y => g y w v from funext fun y => hs y v w]

private theorem formula (hp : ∀ x v, v ≠ 0 → 0 < g x v v) (x u v w : V) :
    g x (coefficients g x u v) w =
      (fderiv ℝ g x u v w + fderiv ℝ g x v u w - fderiv ℝ g x w u v) / 2 := by
  change g x ((g x).inverse (lowered (fderiv ℝ g x) u v)) w = _
  rw [(invertible_of_pos (hp x)).self_apply_inverse, lowered_apply]

/-- Each smooth symmetric positive definite metric field on a finite-dimensional
real normed space admits smooth symmetric compatible coefficients. -/
public theorem exists_metric (hg : ContDiff ℝ ∞ g) (hs : ∀ x u v, g x u v = g x v u)
    (hp : ∀ x v, v ≠ 0 → 0 < g x v v) : ∃ G : SmoothMetric V, G.g = g := by
  refine ⟨⟨g, coefficients g, hg, smooth_coefficients hg hp, hs, hp, ?_, ?_⟩, rfl⟩
  · intro x u v
    apply (invertible_of_pos (hp x)).injective
    ext w
    rw [formula hp, formula hp, derivative_symm hg hs x w, add_comm]
  · intro x u v w
    rw [hs x v, formula hp, formula hp, derivative_symm hg hs x u v w]
    ring

end MathlibExt.Geometry.TorusCollapse
