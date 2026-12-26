/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.EndpointVariation
public import MathlibExt.Geometry.TorusCollapse.MetricSegment
import Mathlib.Tactic.Linarith

/-!
# An upper support for squared distance

For an endpoint moving with zero covariant acceleration at the time
of contact, use the energy of a variation of any minimizing segment.
The curvature bound controls the second derivative at contact.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "I" => Set.Icc (0 : ℝ) 1
local notation "ds" => ((1, 0) : ℝ × ℝ)
local notation "dt" => ((0, 1) : ℝ × ℝ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : SmoothMetric V} {B : ℝ} {X Y : ℝ → V} {x : V}

private theorem energy_upper (h : G.Bounds B) {W : ℝ × ℝ → V}
    (hw : ContDiff ℝ ∞ W) (s : ℝ) :
    G.distance (W (s, 0)) (W (s, 1)) ^ 2 ≤ G.energy W s := by
  have hc := h.distance_sq_le (X := fun t => W (s, t))
    (hw.comp ((contDiff_const (c := s)).prodMk contDiff_id))
  have he : deriv (fun t => W (s, t)) = fun t => partialD dt W (s, t) :=
    funext fun t => (hasDerivAt_right hw s t).deriv
  change _ ≤ ∫ t in (0 : ℝ)..1, G.sq (W (s, t)) (deriv (fun t => W (s, t)) t) at hc
  rw [he] at hc
  exact hc

/-- In a real Banach space with uniform metric bounds and the coordinate
curvature lower bound, let `X` be a segment from `x` to `Y 0` of length
at most `2r`. Suppose `Y` is smooth with zero covariant acceleration at
zero and squared speed `l² ≤ r²` there. Squared distance from `x` along
`Y` has a smooth upper support at zero with the given first derivative
and second derivative at most `2(l² + 4r⁴/3)`. -/
public theorem energy_support [CompleteSpace V] (h : G.Bounds B) (hk : G.LowerBound)
    (hx : G.Segment X x (Y 0)) (hy : ContDiff ℝ ∞ Y)
    (ha : HasDerivAt (deriv Y) (-G.gamma (Y 0) (deriv Y 0) (deriv Y 0)) 0)
    {l r : ℝ} (hl : G.sq (Y 0) (deriv Y 0) = l ^ 2) (hr : l ^ 2 ≤ r ^ 2)
    (hd : G.distance x (Y 0) ≤ 2 * r) :
    ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ s, G.distance x (Y s) ^ 2 ≤ e s) ∧
      e 0 = G.distance x (Y 0) ^ 2 ∧
      deriv e 0 = 2 * G.g (Y 0) (deriv X 1) (deriv Y 0) ∧
      deriv (deriv e) 0 ≤ 2 * (l ^ 2 + 4 * r ^ 4 / 3) := by
  obtain ⟨P, hp, hv, hp'⟩ := G.parallel_terminal hx.smooth (deriv Y 0)
  obtain ⟨W, hw⟩ := endpoint_variation hx.smooth hy hp hx.finish hv
  have he (t) (ht : t ∈ I) : G.sq (X t) (P t) = l ^ 2 := by
    rw [hp'.sq_eq hx.smooth (Set.right_mem_Icc.mpr zero_le_one) ht, hx.finish, hv, hl]
  refine ⟨G.energy W, G.smooth_energy hw.smooth, fun s => ?_, ?_, ?_, ?_⟩
  · have hu := energy_upper h hw.smooth s
    rwa [hw.start, hw.finish, hx.start] at hu
  · unfold energy
    have hu : (∫ t in (0 : ℝ)..1, G.g (W (0,t)) (partialD dt W (0,t))
        (partialD dt W (0,t))) = ∫ _ in (0 : ℝ)..1, G.distance x (Y 0) ^ 2 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      dsimp only
      rw [hw.center, hw.time]
      exact hx.speed t ht
    rw [hu, intervalIntegral.integral_const, sub_zero, one_smul]
  · rw [G.first_variation hw.smooth (fun _ ht => hw.central hx.toGeodesic ht)]
    simp only [pair, hw.field, hw.time, hw.center, one_smul, zero_smul,
      map_zero, zero_apply, sub_zero, hv, hx.finish, G.symm (Y 0) (deriv Y 0)]
  · refine G.second_variation_le hw.smooth hk (fun _ ht => hw.central hx.toGeodesic ht)
      (hw.fixed G) (hw.moving ha) hr (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · rw [pair, hw.center, hw.time]
      exact (hx.speed t ht).le.trans (pow_le_pow_left₀ (G.distance_nonneg _ _) hd 2)
    · rw [pair, hw.center, hw.field]
      exact (G.sq_smul _ _ _).trans (congrArg (t ^ 2 * ·) (he t ht))
    · rw [pair, hw.center, hw.field_derivative hp' ht]
      exact he t ht

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
