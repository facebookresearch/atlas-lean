/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.DistanceSlope
public import MathlibExt.Geometry.TorusCollapse.Geodesic
import Mathlib.Tactic.Linarith

/-!
# Distance-minimizing geodesic segments

The comparison with integrated speed gives an energy lower bound on
the unit interval. It also proves that the geodesic obtained from
discrete minimizers attains the distance and that reversing it cannot
increase distance. All metric comparisons here assume uniform bounds.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V)

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "I" => Set.Icc (0 : ℝ) 1

/-- A geodesic on the unit interval, smooth on the line, whose squared
speed equals the squared distance between its prescribed endpoints. -/
public structure Segment (X : ℝ → V) (x y : V) extends G.Geodesic X where
  start : X 0 = x
  finish : X 1 = y
  speed : ∀ t ∈ I, G.sq (X t) (deriv X t) = G.distance x y ^ 2

variable {G} {B : ℝ} {X : ℝ → V} {x y : V} {a b : ℝ}

/-- Under uniform metric bounds the distance between points on a smooth
curve is bounded by its integrated speed in increasing time. -/
public theorem Bounds.distance_integral (h : G.Bounds B) (hx : ContDiff ℝ ∞ X) (hab : a ≤ b) :
    G.distance (X a) (X b) ≤ ∫ t in a..b, Real.sqrt (G.sq (X t) (deriv X t)) := by
  have hc := G.continuous_sq.comp (hx.continuous.prodMk
    (contDiff_infty_iff_deriv.mp hx).2.continuous)
  have he := G.increase_le_integral hab
    ((h.continuous_distance (X a)).comp hx.continuous).continuousOn hc.sqrt
    (fun t _ => ⟨X, deriv X t, (hx.differentiable (by simp) t).hasDerivAt, rfl,
      Filter.Eventually.of_forall fun s => by
        change G.distance (X a) (X s) - G.distance (X a) (X t) ≤ _
        linarith [G.distance_triangle (X a) (X t) (X s)]⟩)
  simpa only [Function.comp_apply, Function.uncurry_apply_pair,
    G.distance_self, sub_zero] using he

/-- Under uniform bounds a smooth curve with squared speed at most `r²`
on an ordered interval, for `r ≥ 0`, covers at most `(b-a)r` in distance. -/
public theorem Bounds.distance_speed (h : G.Bounds B) (hx : ContDiff ℝ ∞ X) (hab : a ≤ b)
    {r : ℝ} (hr : 0 ≤ r) (hs : ∀ t ∈ Set.Icc a b, G.sq (X t) (deriv X t) ≤ r ^ 2) :
    G.distance (X a) (X b) ≤ (b - a) * r := by
  have hc := (G.continuous_sq.comp (hx.continuous.prodMk
    (contDiff_infty_iff_deriv.mp hx).2.continuous)).sqrt
  apply (h.distance_integral hx hab).trans
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    (hc.intervalIntegrable a b)
    (intervalIntegrable_const (c := r)) (fun t ht => (Real.sqrt_le_iff.mpr ⟨hr, hs t ht⟩))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, Function.comp_apply,
    Function.uncurry_apply_pair] using hi

/-- Under uniform metric bounds the energy on the unit interval of a curve
smooth on the real line is at least the squared distance between its endpoints. -/
public theorem Bounds.distance_sq_le (h : G.Bounds B) (hx : ContDiff ℝ ∞ X) :
    G.distance (X 0) (X 1) ^ 2 ≤ ∫ t in (0 : ℝ)..1, G.sq (X t) (deriv X t) := by
  let r := G.distance (X 0) (X 1)
  let q := fun t => G.sq (X t) (deriv X t)
  have hc : Continuous q := G.continuous_sq.comp (hx.continuous.prodMk
    (contDiff_infty_iff_deriv.mp hx).2.continuous)
  have he : ∀ t ∈ I, 2 * r * Real.sqrt (q t) ≤ q t + r ^ 2 := by
    intro t _
    have hq : 0 ≤ q t := G.nonneg_sq _ _
    nlinarith [Real.sq_sqrt hq, sq_nonneg (Real.sqrt (q t) - r)]
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((continuous_const.mul hc.sqrt).intervalIntegrable _ _)
    ((hc.add continuous_const).intervalIntegrable _ _) he
  simp only [Pi.mul_apply, Pi.add_apply] at hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hc.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, one_smul] at hi
  have hd : r ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (q t) := h.distance_integral hx zero_le_one
  change r ^ 2 ≤ ∫ t in (0 : ℝ)..1, q t
  nlinarith only [hi, mul_le_mul_of_nonneg_left hd (show 0 ≤ r from G.distance_nonneg _ _)]

variable [FiniteDimensional ℝ V]

/-- In finite dimensions uniform bounds give a segment between any two points. -/
public theorem Bounds.segment (h : G.Bounds B) (x y : V) : ∃ X, G.Segment X x y := by
  obtain ⟨X, hg, a, b, hs⟩ := exists_geodesic h x y
  refine ⟨X, hg, a, b, fun t ht => le_antisymm (hs _ ht) ?_⟩
  have he := h.distance_sq_le hg.smooth
  rw [a, b] at he
  apply he.trans
  have he' : ∫ u in (0 : ℝ)..1, G.sq (X u) (deriv X u) =
      ∫ _ in (0 : ℝ)..1, G.sq (X t) (deriv X t) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    exact fun u hu => hg.parallel.sq_eq hg.smooth ht hu
  rw [he', intervalIntegral.integral_const, sub_zero, one_smul]

private theorem reverse_le (h : G.Bounds B) (x y : V) : G.distance y x ≤ G.distance x y := by
  obtain ⟨X, hg⟩ := h.segment x y
  have hc : ContDiff ℝ ∞ (fun t : ℝ => X (1 - t)) := hg.smooth.comp (by fun_prop)
  have he (t : ℝ) (ht : t ∈ I) :
      G.sq (X (1 - t)) (deriv (fun u => X (1 - u)) t) ≤ G.distance x y ^ 2 := by
    have hd := (hg.smooth.differentiable (by simp) (1 - t)).hasDerivAt.scomp t
      ((hasDerivAt_id' t).const_sub 1)
    rw [show (fun u => X (1 - u)) = X ∘ (fun u => 1-u) from rfl, hd.deriv, G.sq_smul,
      hg.speed _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    norm_num
  simpa [hg.start, hg.finish] using h.distance_speed hc zero_le_one (G.distance_nonneg _ _) he

/-- In finite dimensions with uniform bounds, the distance is symmetric. -/
public theorem Bounds.symm (h : G.Bounds B) (x y : V) : G.distance x y = G.distance y x :=
  le_antisymm (reverse_le h y x) (reverse_le h x y)

/-- In finite dimensions with uniform bounds the ambient distance is
at most the bound times the discrete distance. -/
public theorem Bounds.ambient (h : G.Bounds B) (x y : V) :
    dist x y ≤ B * G.distance x y := by
  obtain ⟨X, hg⟩ := h.segment x y
  rw [dist_comm, dist_eq_norm, ← hg.start, ← hg.finish]
  apply norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hg.smooth.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
  intro t ht
  rw [hg.start, hg.finish]
  have hb := h.one
  have hd := G.distance_nonneg x y
  have he := h.lower (X t) (deriv X t)
  rw [hg.speed t (Set.mem_Icc_of_Ico ht)] at he
  nlinarith only [he, mul_le_mul_of_nonneg_right (show B ≤ B ^ 2 by nlinarith)
    (sq_nonneg (G.distance x y)), mul_nonneg (le_trans zero_le_one hb) hd, norm_nonneg (deriv X t)]

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
