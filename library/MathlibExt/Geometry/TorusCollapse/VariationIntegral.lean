/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.CoordinateConnection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Probability.Diffusion.FokkerPlanckFreeEnergy
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Energy of a smooth two-parameter map

The first parameter varies a path. The second is time in the unit interval.
Differentiate the energy integral in the first parameter, leaving covariant
time derivatives in the integrand. Both differentiations use
`MathlibExt.Probability.FokkerPlanck.integral_hasDerivAt`.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "P" => ℝ × ℝ
local notation "ds" => ((1, 0) : P)
local notation "dt" => ((0, 1) : P)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : P → V}

/-- Differentiation in the variation parameter of a smooth two-parameter map. -/
public theorem hasDerivAt_left (hX : ContDiff ℝ ∞ X) (s t : ℝ) :
    HasDerivAt (fun r => X (r, t)) (partialD ds X (s, t)) s :=
  (hX.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))

/-- Differentiation in time of a smooth two-parameter map. -/
public theorem hasDerivAt_right (hX : ContDiff ℝ ∞ X) (s t : ℝ) :
    HasDerivAt (fun r => X (s, r)) (partialD dt X (s, t)) t :=
  (hX.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))

namespace SmoothMetric

variable (G : SmoothMetric V) {A B : P → V}

/-- The integral of squared speed of the path at parameter `s`, over times zero to one. -/
@[expose] public noncomputable def energy (X : P → V) (s : ℝ) :=
  ∫ t in (0 : ℝ)..1, G.g (X (s, t)) (partialD dt X (s, t)) (partialD dt X (s, t))

/-- Pair the two fields at the points of the variation. -/
@[expose] public noncomputable def pair (X A B : P → V) (z : P) :=
  G.g (X z) (A z) (B z)

/-- For a smooth map and smooth fields the metric pairing is smooth. -/
public theorem smooth_pair (hX : ContDiff ℝ ∞ X) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (G.pair X A B) :=
  ((G.smooth.comp hX).clm_apply hA).clm_apply hB

/-- A smooth two-parameter map has smooth energy as a function of the
variation parameter, by `ContDiff.parametric_intervalIntegral`. -/
public theorem smooth_energy (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (G.energy X) :=
  (G.smooth_pair hX (smooth_partialD hX dt) (smooth_partialD hX dt)).parametric_intervalIntegral

/-- Along a smooth map, integrate the time derivative of the metric
pairing of two smooth fields over the unit interval to get its endpoint difference. -/
public theorem integrate_time (hX : ContDiff ℝ ∞ X) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (s : ℝ) :
    (∫ t in (0 : ℝ)..1, partialD dt (G.pair X A B) (s, t)) =
      G.pair X A B (s, 1) - G.pair X A B (s, 0) := by
  have h := G.smooth_pair hX hA hB
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_right h s t)
    (((smooth_partialD h dt).continuous.comp
      (continuous_const.prodMk continuous_id')).intervalIntegrable _ _)

/-- For a smooth variation the energy derivative is twice the integral
of the time covariant derivative of the variation field against velocity. -/
public theorem energy_deriv (hX : ContDiff ℝ ∞ X) (s : ℝ) :
    deriv (G.energy X) s =
      2 * ∫ t in (0 : ℝ)..1, G.pair X (G.cov X dt (partialD ds X)) (partialD dt X) (s, t) := by
  have ht := smooth_partialD hX dt
  let f := G.pair X (partialD dt X) (partialD dt X)
  have h : ContDiff ℝ ∞ f := G.smooth_pair hX ht ht
  have e := (MathlibExt.Probability.FokkerPlanck.integral_hasDerivAt
    (Function.curry f) (Function.curry (partialD ds f)) 0 1 s
    h.continuous (smooth_partialD h ds).continuous
    (hasDerivAt_left h)).deriv
  refine e.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold f pair
  dsimp only [Function.curry]
  rw [G.pairing hX ht ht, G.mixed hX ds dt, G.symm _ (partialD dt X _), two_mul]

/-- For a smooth variation the second energy derivative is twice the
integral of the parameter derivative of the first variation integrand. -/
public theorem energy_second (hX : ContDiff ℝ ∞ X) (s : ℝ) :
    deriv (deriv (G.energy X)) s = 2 * ∫ t in (0 : ℝ)..1,
      partialD ds (G.pair X (G.cov X dt (partialD ds X)) (partialD dt X)) (s, t) := by
  let f := G.pair X (G.cov X dt (partialD ds X)) (partialD dt X)
  have h : ContDiff ℝ ∞ f :=
    G.smooth_pair hX (G.smooth_cov hX dt (smooth_partialD hX ds)) (smooth_partialD hX dt)
  rw [funext (G.energy_deriv hX)]
  exact ((MathlibExt.Probability.FokkerPlanck.integral_hasDerivAt
    (Function.curry f) (Function.curry (partialD ds f)) 0 1 s
    h.continuous (smooth_partialD h ds).continuous
    (hasDerivAt_left h)).const_mul 2).deriv

end SmoothMetric
end MathlibExt.Geometry.TorusCollapse
