/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

/-!
# Covariant differentiation in linear coordinates

For a smooth metric with smooth symmetric compatible coefficients,
differentiate a smooth field along a smooth map from a real normed space.
For constant parameter directions the commutator is the coordinate
curvature operator.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth symmetric positive definite metric on a real normed space together with
smooth symmetric connection coefficients satisfying metric compatibility. -/
public structure SmoothMetric (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  g : V → V →L[ℝ] V →L[ℝ] ℝ
  gamma : V → V →L[ℝ] V →L[ℝ] V
  smooth : ContDiff ℝ ∞ g
  smooth_gamma : ContDiff ℝ ∞ gamma
  symm : ∀ x u v, g x u v = g x v u
  pos : ∀ x v, v ≠ 0 → 0 < g x v v
  torsion : ∀ x u v, gamma x u v = gamma x v u
  compatible : ∀ x u v w, fderiv ℝ g x u v w = g x (gamma x u v) w + g x v (gamma x u w)

/-- The directional derivative in a fixed direction of the parameter space. -/
@[expose] public noncomputable def partialD (u : E) (A : E → V) (z : E) :=
  fderiv ℝ A z u

/-- A constant directional derivative of a smooth map is smooth by
`ContDiff.fderiv_right` and `ContDiff.clm_apply`. -/
public theorem smooth_partialD {A : E → V} (hA : ContDiff ℝ ∞ A) (u : E) :
    ContDiff ℝ ∞ (partialD u A) :=
  (hA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Constant directional derivatives commute on smooth maps by
`ContDiffAt.isSymmSndFDerivAt`. -/
public theorem partialD_comm {A : E → V} (hA : ContDiff ℝ ∞ A) (u v z : E) :
    partialD u (partialD v A) z = partialD v (partialD u A) z := by
  have h := ((hA.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have he (a b : E) : partialD a (partialD b A) z = fderiv ℝ (fderiv ℝ A) z a b := by
    unfold partialD
    rw [(h.clm_apply (hasFDerivAt_const b z)).fderiv]
    simp
  rw [he, he]
  exact (hA.contDiffAt.isSymmSndFDerivAt (by simp)) u v

namespace SmoothMetric

variable (G : SmoothMetric V) {X A B : E → V}

/-- The covariant derivative of `A` along `X` in parameter direction `u`. -/
@[expose] public noncomputable def cov (X : E → V) (u : E) (A : E → V) (z : E) :=
  partialD u A z + G.gamma (X z) (partialD u X z) (A z)

/-- The curvature in linear coordinates, with the derivative in `u` first. -/
@[expose] public noncomputable def curvature (x u v w : V) :=
  fderiv ℝ G.gamma x u v w - fderiv ℝ G.gamma x v u w +
    G.gamma x u (G.gamma x v w) - G.gamma x v (G.gamma x u w)

/-- The curvature numerator on every ordered pair is bounded below by
minus the product of the squared metric norms. -/
@[expose] public def LowerBound : Prop :=
  ∀ x u v, -(G.g x u u * G.g x v v) ≤ G.g x (G.curvature x u v v) u

/-- Along a smooth map, the covariant derivative in a constant direction
takes smooth fields to smooth fields. -/
public theorem smooth_cov (hX : ContDiff ℝ ∞ X) (u : E) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (G.cov X u A) :=
  (smooth_partialD hA u).add
    (((G.smooth_gamma.comp hX).clm_apply (smooth_partialD hX u)).clm_apply hA)

private theorem bilinear {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {b : V → V →L[ℝ] V →L[ℝ] W} (hb : ContDiff ℝ ∞ b)
    (hX : ContDiff ℝ ∞ X) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (u z : E) :
    partialD u (fun y => b (X y) (A y) (B y)) z =
      b (X z) (A z) (partialD u B z) + (b (X z) (partialD u A z) (B z) +
        fderiv ℝ b (X z) (partialD u X z) (A z) (B z)) := by
  have h := (hb.differentiable (by simp) (X z)).hasFDerivAt.comp z
    (hX.differentiable (by simp) z).hasFDerivAt
  have d := (h.clm_apply (hA.differentiable (by simp) z).hasFDerivAt).clm_apply
    (hB.differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] W => L u) d.fderiv

/-- The derivative of the metric pairing of two smooth fields along a
smooth map is the sum of the two covariant derivative pairings. -/
public theorem pairing (hX : ContDiff ℝ ∞ X) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (u z : E) :
    partialD u (fun y => G.g (X y) (A y) (B y)) z =
      G.g (X z) (G.cov X u A z) (B z) + G.g (X z) (A z) (G.cov X u B z) := by
  rw [bilinear G.smooth hX hA hB, G.compatible]
  simp only [cov, map_add, add_apply]
  abel

/-- The two mixed covariant derivatives of a smooth parametrization agree
when applied to its velocities in constant parameter directions. -/
public theorem mixed (hX : ContDiff ℝ ∞ X) (u v z : E) :
    G.cov X u (partialD v X) z = G.cov X v (partialD u X) z := by
  unfold cov
  rw [partialD_comm hX u v, G.torsion]

private theorem expand (hX : ContDiff ℝ ∞ X) (hA : ContDiff ℝ ∞ A) (u v z : E) :
    G.cov X u (G.cov X v A) z =
      partialD u (partialD v A) z +
        (G.gamma (X z) (partialD v X z) (partialD u A z) +
        (G.gamma (X z) (partialD u (partialD v X) z) (A z) +
        fderiv ℝ G.gamma (X z) (partialD u X z) (partialD v X z) (A z))) +
        G.gamma (X z) (partialD u X z) (G.cov X v A z) := by
  rw [cov]
  apply congrArg (· + G.gamma (X z) (partialD u X z) (G.cov X v A z))
  have h := (((G.smooth_gamma.comp hX).clm_apply (smooth_partialD hX v)).clm_apply hA)
  rw [← bilinear G.smooth_gamma hX (smooth_partialD hX v) hA]
  exact congrArg (fun L : E →L[ℝ] V => L u)
    (((smooth_partialD hA v).differentiable (by simp) z).hasFDerivAt.add
      (h.differentiable (by simp) z).hasFDerivAt).fderiv

/-- For smooth `X` and a smooth field `A` along it, the commutator of
covariant derivatives in constant directions acts by curvature. -/
public theorem commutator (hX : ContDiff ℝ ∞ X) (hA : ContDiff ℝ ∞ A) (u v z : E) :
    G.cov X u (G.cov X v A) z - G.cov X v (G.cov X u A) z =
      G.curvature (X z) (partialD u X z) (partialD v X z) (A z) := by
  rw [G.expand hX hA, G.expand hX hA v, partialD_comm hA u v, partialD_comm hX u v]
  simp only [curvature, cov, map_add]
  abel

end SmoothMetric
end MathlibExt.Geometry.TorusCollapse
