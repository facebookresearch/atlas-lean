/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.VariationIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Second variation for the metric in linear coordinates

Write `T` for the time velocity and `J` for the variation field. Along
the central geodesic the second derivative of half the energy consists
of the index integral and an endpoint acceleration term. The formula is
local in the metric and needs no periodicity.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "P" => ℝ × ℝ
local notation "ds" => ((1, 0) : P)
local notation "dt" => ((0, 1) : P)
local notation "I" => Set.Icc (0 : ℝ) 1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V) {X : P → V}

local notation "T" => partialD dt X
local notation "J" => partialD ds X

/-- The index integrand is the squared norm of the time covariant
derivative of the variation field minus the curvature numerator. -/
@[expose] public noncomputable def indexDensity (X : P → V) (z : P) :=
  G.g (X z) (G.cov X dt (partialD ds X) z) (G.cov X dt (partialD ds X) z) -
    G.g (X z) (G.curvature (X z) (partialD dt X z) (partialD ds X z)
      (partialD ds X z)) (partialD dt X z)

private theorem time_pair {A : P → V} (hX : ContDiff ℝ ∞ X) (hA : ContDiff ℝ ∞ A)
    {z : P} (h : G.cov X dt T z = 0) :
    partialD dt (G.pair X A T) z = G.pair X (G.cov X dt A) T z := by
  unfold pair
  rw [G.pairing hX hA (smooth_partialD hX dt), h, map_zero, add_zero]

/-- In a smooth variation whose central path is geodesic on the unit
interval, the first energy derivative at zero is twice the final pairing
of variation and velocity minus twice the initial pairing. -/
public theorem first_variation (hX : ContDiff ℝ ∞ X)
    (h : ∀ t ∈ I, G.cov X dt T (0, t) = 0) :
    deriv (G.energy X) 0 = 2 * (G.pair X J T (0, 1) - G.pair X J T (0, 0)) := by
  rw [G.energy_deriv hX, ← G.integrate_time hX (smooth_partialD hX ds) (smooth_partialD hX dt)]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  exact fun t ht => (G.time_pair hX (smooth_partialD hX ds) (h t ht)).symm

private theorem index_eq (hX : ContDiff ℝ ∞ X) {z : P} (h : G.cov X dt T z = 0) :
    G.indexDensity X z = partialD ds (G.pair X (G.cov X dt J) T) z -
      partialD dt (G.pair X (G.cov X ds J) T) z := by
  have hJ := smooth_partialD hX ds
  rw [G.time_pair hX (G.smooth_cov hX ds hJ) h]
  unfold indexDensity pair
  rw [G.pairing hX (G.smooth_cov hX dt hJ) (smooth_partialD hX dt), G.mixed hX ds dt,
    ← G.commutator hX hJ dt ds, map_sub, sub_apply]
  ring

private theorem index_integrable (hX : ContDiff ℝ ∞ X)
    (h : ∀ t ∈ I, G.cov X dt T (0, t) = 0) :
    IntervalIntegrable (fun t => G.indexDensity X (0, t)) MeasureTheory.volume 0 1 := by
  have p (u v : P) := (smooth_partialD (G.smooth_pair hX
    (G.smooth_cov hX v (smooth_partialD hX ds)) (smooth_partialD hX dt)) u).continuous
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact (((p ds dt).sub (p dt ds)).comp
    (continuous_const.prodMk continuous_id')).continuousOn.congr fun t ht => G.index_eq hX (h t ht)

/-- For a smooth variation whose central path is geodesic for times
zero to one, half the second energy derivative at zero is the index
integral plus the endpoint difference of the pairings of variation
acceleration with time velocity. -/
public theorem second_variation (hX : ContDiff ℝ ∞ X)
    (h : ∀ t ∈ I, G.cov X dt T (0, t) = 0) :
    deriv (deriv (G.energy X)) 0 = 2 * ((∫ t in (0 : ℝ)..1, G.indexDensity X (0, t)) +
      (G.pair X (G.cov X ds J) T (0, 1) - G.pair X (G.cov X ds J) T (0, 0))) := by
  have ha := G.smooth_cov hX ds (smooth_partialD hX ds)
  have hb := smooth_partialD hX dt
  have hc := (smooth_partialD (G.smooth_pair hX ha hb) dt).continuous
  rw [G.energy_second hX, ← G.integrate_time hX ha hb,
    ← intervalIntegral.integral_add (G.index_integrable hX h)
      (g := fun t => partialD dt (G.pair X (G.cov X ds J) T) (0, t))
      ((hc.comp (continuous_const.prodMk continuous_id')).intervalIntegrable 0 1)]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  exact fun t ht => sub_eq_iff_eq_add.mp (G.index_eq hX (h t ht)).symm

private theorem cost {x y l r t a : ℝ} (hx : x ≤ (2 * r) ^ 2) (hy : y = t ^ 2 * l ^ 2)
    (hl : l ^ 2 ≤ r ^ 2) (ha : -(x * y) ≤ a) :
    l ^ 2 - a ≤ l ^ 2 + 4 * r ^ 4 * t ^ 2 := by
  rw [hy] at ha
  have h := mul_le_mul hx (mul_le_mul_of_nonneg_left hl (sq_nonneg t))
    (mul_nonneg (sq_nonneg t) (sq_nonneg l)) (sq_nonneg _)
  nlinarith only [h, ha]

/-- Assume the curvature numerator lower bound and a smooth variation
whose central path is geodesic with squared speed at most `(2r)²`. Suppose
that over the unit interval at parameter zero the variation field has
squared norm `t²l²` and its covariant time derivative has squared norm
`l² ≤ r²`. If both endpoint variation accelerations vanish at zero,
the second energy derivative there is at most `2(l² + 4r⁴/3)`. -/
public theorem second_variation_le (hX : ContDiff ℝ ∞ X) (hk : G.LowerBound)
    (h : ∀ t ∈ I, G.cov X dt T (0, t) = 0) (h₀ : G.cov X ds J (0, 0) = 0)
    (h₁ : G.cov X ds J (0, 1) = 0) {l r : ℝ} (hl : l ^ 2 ≤ r ^ 2)
    (ht : ∀ t ∈ I, G.pair X T T (0, t) ≤ (2 * r) ^ 2)
    (hj : ∀ t ∈ I, G.pair X J J (0, t) = t ^ 2 * l ^ 2)
    (hd : ∀ t ∈ I, G.pair X (G.cov X dt J) (G.cov X dt J) (0, t) = l ^ 2) :
    deriv (deriv (G.energy X)) 0 ≤ 2 * (l ^ 2 + 4 * r ^ 4 / 3) := by
  rw [G.second_variation hX h]
  simp only [pair, h₀, h₁, map_zero, zero_apply, sub_zero, add_zero]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  have hc : Continuous (fun t : ℝ => 4 * r ^ 4 * t ^ 2) := by fun_prop
  refine (intervalIntegral.integral_mono_on zero_le_one (G.index_integrable hX h)
    (intervalIntegrable_const.add (hc.intervalIntegrable 0 1))
    (g := fun t => l ^ 2 + 4 * r ^ 4 * t ^ 2) ?_).trans ?_
  · intro t ht'
    have he := hd t ht'
    unfold pair at he
    unfold indexDensity
    rw [he]
    exact cost (ht t ht') (hj t ht') hl (hk _ _ _)
  · rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    linarith

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
