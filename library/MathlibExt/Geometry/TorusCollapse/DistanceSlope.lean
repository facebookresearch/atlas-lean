/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.ChainMinimum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-!
# Distance and the speed of comparison paths

Estimate a small chord by the maximum speed on its straight segment.
For a differentiable path this gives the sharp upper bound for the
right slopes of functions whose increase is dominated by distance.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V)

/-- Scaling a vector multiplies its squared length by the squared scalar. -/
public theorem sq_smul (x v : V) (r : ℝ) : G.sq x (r • v) = r ^ 2 * G.sq x v := by
  simp only [sq, map_smul, smul_apply, smul_eq_mul]
  ring

/-- The squared length depends continuously on both arguments. -/
public theorem continuous_sq : Continuous (Function.uncurry G.sq) := by
  have := G.smooth.continuous
  unfold Function.uncurry sq
  fun_prop

variable {G} {B : ℝ}

/-- Under uniform metric bounds the discrete distance is at most the
bound times the ambient distance. -/
public theorem Bounds.distance_le (h : G.Bounds B) (x y : V) :
    G.distance x y ≤ B * dist x y := by
  have hb : 0 ≤ B := le_trans zero_le_one h.one
  rw [dist_comm, dist_eq_norm]
  apply G.distance_line (by positivity)
  intro t _
  let z := x + t • (y - x)
  have he := (G.g z).le_opNorm₂ (y - x) (y - x)
  apply le_trans (le_trans (le_abs_self _) he)
  rw [mul_pow, pow_two ‖y - x‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((h.upper z).trans (by nlinarith [h.one] : B ≤ B ^ 2)) (norm_nonneg _)) (norm_nonneg _)

/-- Under uniform metric bounds, distance from any fixed point is continuous. -/
public theorem Bounds.continuous_distance (h : G.Bounds B) (x : V) :
    Continuous (G.distance x) := by
  have hb : 0 ≤ B := le_trans zero_le_one h.one
  refine (LipschitzWith.of_dist_le_mul (K := ⟨B, hb⟩) ?_).continuous
  intro y z
  rw [Real.dist_eq, abs_sub_le_iff]
  change _ ≤ B * dist y z ∧ _ ≤ B * dist y z
  constructor <;> linarith [G.distance_triangle x y z, G.distance_triangle x z y,
    h.distance_le y z, h.distance_le z y, dist_comm y z,
    show B * dist z y = B * dist y z by rw [dist_comm]]

private theorem short_chord {X : ℝ → V} {v : V} {t r : ℝ} (hd : HasDerivAt X v t)
    (hr : Real.sqrt (G.sq (X t) v) < r) :
    ∀ᶠ s in nhdsWithin t (Set.Ioi t), G.distance (X t) (X s) ≤ r * (s - t) := by
  have hr' := (Real.sqrt_nonneg _).trans_lt hr
  have he : G.sq (X t) v < r ^ 2 := (Real.sqrt_lt' hr').mp hr
  have h : ∀ᶠ p in nhds (X t, v), G.sq p.1 p.2 < r ^ 2 :=
    G.continuous_sq.continuousAt.eventually (gt_mem_nhds he)
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp h
  have h₁ := (hd.continuousAt.continuousWithinAt (s := Set.Ioi t)).eventually
    (Metric.ball_mem_nhds _ hδ)
  have h₂ := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually
    (Metric.ball_mem_nhds _ hδ)
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with s hs hs' hst
  have hp : 0 < s - t := sub_pos.mpr hst
  apply G.distance_line (by positivity)
  intro u hu
  let z := X t + u • (X s - X t)
  have hz : dist z (X t) < δ := by
    rw [dist_eq_norm, show z - X t = u • (X s - X t) by simp [z], norm_smul,
      Real.norm_of_nonneg hu.1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hu.2).trans_lt hs
  have hq := hh (y := (z, slope X t s)) (by rw [Prod.dist_eq]; exact max_lt hz hs')
  change G.sq z (X s - X t) ≤ _
  have heq : G.sq z (X s - X t) = (s - t) ^ 2 * G.sq z (slope X t s) := by
    rw [← G.sq_smul, sub_smul_slope]
    rfl
  rw [heq, mul_pow, mul_comm (r ^ 2)]
  exact mul_le_mul_of_nonneg_left hq.le (sq_nonneg _)

/-- A continuous real function on a closed interval has increase at most
the integral of a speed continuous on the real line if at each point before the right end
its local increase is dominated by distance along a differentiable curve
having that speed there. -/
public theorem increase_le_integral (G : SmoothMetric V) {f r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hr : Continuous r)
    (h : ∀ t ∈ Set.Ico a b, ∃ (X : ℝ → V) (v : V), HasDerivAt X v t ∧
      Real.sqrt (G.sq (X t) v) = r t ∧
      ∀ᶠ s in nhds t, f s - f t ≤ G.distance (X t) (X s)) :
    f b - f a ≤ ∫ s in a..b, r s := by
  let H := fun t => f a + ∫ u in a..t, r u
  have hh (t) : HasDerivAt H (r t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable a t)
      hr.aestronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt).const_add _
  have hc : Continuous H := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  have he : f b ≤ H b := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary hf (by simp [H]) hc.continuousOn
      (fun t _ => (hh t).hasDerivWithinAt) ?_ (Set.right_mem_Icc.mpr hab)
    intro t ht c htc
    obtain ⟨X, v, hd, hv, hs⟩ := h t ht
    obtain ⟨d, hd₁, hd₂⟩ := exists_between htc
    have h' := short_chord hd (hv.trans_lt hd₁)
    apply Filter.Eventually.frequently
    filter_upwards [h', hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h1 h2 h3
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h3)]
    exact (h2.trans h1).trans_lt (mul_lt_mul_of_pos_right hd₂ (sub_pos.mpr h3))
  unfold H at he
  linarith

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
