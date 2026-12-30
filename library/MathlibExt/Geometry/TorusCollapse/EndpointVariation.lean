/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.ParallelTransport
public import MathlibExt.Geometry.TorusCollapse.PeriodicVariation
import Mathlib.Tactic.Module

/-!
# A moving endpoint variation

Along the central geodesic, prescribe time times the parallel translate
of the endpoint velocity as variation field. A correction with vanishing
first derivative makes the endpoint follow the given curve exactly.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "I" => Set.Icc (0 : ℝ) 1
local notation "ds" => ((1, 0) : ℝ × ℝ)
local notation "dt" => ((0, 1) : ℝ × ℝ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : SmoothMetric V} {X Y P : ℝ → V} {W : ℝ × ℝ → V}

/-- A smooth variation with central path `X`, fixed start, final path
`Y`, and first variation field `t • P t`. -/
public structure EndpointVariation (X Y P : ℝ → V) (W : ℝ × ℝ → V) : Prop where
  smooth : ContDiff ℝ ∞ W
  center : ∀ t, W (0, t) = X t
  start : ∀ s, W (s, 0) = X 0
  finish : ∀ s, W (s, 1) = Y s
  field : ∀ t : ℝ, partialD ds W (0, t) = t • P t

/-- Given smooth paths and a smooth field with matching terminal
position and initial endpoint velocity, such a variation exists. -/
public theorem endpoint_variation (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y)
    (hp : ContDiff ℝ ∞ P) (he : X 1 = Y 0) (hv : P 1 = deriv Y 0) :
    ∃ W, EndpointVariation X Y P W := by
  let W := fun z : ℝ × ℝ =>
    X z.2 + z.2 • (Y z.1 - Y 0 + z.1 • (P z.2 - P 1))
  have hw : ContDiff ℝ ∞ W := by unfold W; fun_prop
  refine ⟨W, hw, fun t => by simp [W], fun s => by simp [W], fun s => ?_, fun t => ?_⟩
  · simp [W, he]
  · have h := (((hy.differentiable (by simp) 0).hasDerivAt.sub_const (Y 0)).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const (P t - P 1))).const_smul t
    have hd := (hasDerivAt_left hw 0 t).unique (h.const_add (X t))
    simpa [hv] using hd

namespace EndpointVariation


/-- The time derivative along the central path of the variation. -/
public theorem time (hw : EndpointVariation X Y P W) (t : ℝ) :
    partialD dt W (0, t) = deriv X t := by
  rw [← (hasDerivAt_right hw.smooth 0 t).deriv, show (fun u => W (0, u)) = X from
    funext hw.center]

/-- The central time acceleration vanishes on the unit interval if the
central path is geodesic there. -/
public theorem central (hw : EndpointVariation X Y P W) (hx : G.Geodesic X)
    {t : ℝ} (ht : t ∈ I) : G.cov W dt (partialD dt W) (0, t) = 0 := by
  have h := (hasDerivAt_right (smooth_partialD hw.smooth dt) 0 t)
  rw [show (fun u => partialD dt W (0, u)) = deriv X from funext hw.time] at h
  rw [cov, hw.center, hw.time, h.unique (hx.parallel t ht), neg_add_cancel]

/-- The covariant time derivative of the variation field is `P` on
the unit interval when `P` is parallel there. -/
public theorem field_derivative (hw : EndpointVariation X Y P W) (hp : G.Parallel X P)
    {t : ℝ} (ht : t ∈ I) : G.cov W dt (partialD ds W) (0, t) = P t := by
  have h := hasDerivAt_right (smooth_partialD hw.smooth ds) 0 t
  rw [show (fun u => partialD ds W (0, u)) = (fun u => u • P u) from funext hw.field] at h
  rw [cov, hw.center, hw.time, hw.field, h.unique ((hasDerivAt_id' t).smul (hp t ht)), map_smul]
  module

private theorem boundary (hw : EndpointVariation X Y P W) (G : SmoothMetric V) (t : ℝ) :
    G.cov W ds (partialD ds W) (0, t) = deriv (deriv (fun s => W (s, t))) 0 +
      G.gamma (W (0, t)) (deriv (fun s => W (s, t)) 0) (deriv (fun s => W (s, t)) 0) := by
  have hd : deriv (fun s => W (s, t)) = fun s => partialD ds W (s, t) :=
    funext fun s => (hasDerivAt_left hw.smooth s t).deriv
  rw [cov, hd, (hasDerivAt_left (smooth_partialD hw.smooth ds) 0 t).deriv]

/-- At the fixed endpoint the variation acceleration at parameter zero vanishes. -/
public theorem fixed (hw : EndpointVariation X Y P W) (G : SmoothMetric V) :
    G.cov W ds (partialD ds W) (0, 0) = 0 := by
  rw [hw.boundary G]
  simp [hw.start]

/-- At the moving endpoint the variation acceleration at parameter zero vanishes if
the endpoint path has zero covariant acceleration at zero. -/
public theorem moving (hw : EndpointVariation X Y P W)
    (hy : HasDerivAt (deriv Y) (-G.gamma (Y 0) (deriv Y 0) (deriv Y 0)) 0) :
    G.cov W ds (partialD ds W) (0, 1) = 0 := by
  rw [hw.boundary G, show (fun s => W (s, 1)) = Y from funext hw.finish, hw.finish, hy.deriv,
    neg_add_cancel]

end EndpointVariation
end MathlibExt.Geometry.TorusCollapse.SmoothMetric
