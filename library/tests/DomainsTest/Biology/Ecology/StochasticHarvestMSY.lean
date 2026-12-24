/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Ecology.StochasticHarvestMSY
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the stochastic harvesting yield bounds

**No noise.** With the environment a single point and the growth factor $f(x) = 2 - x$, the mean
return is $x (2 - x)$ and the equilibrium yield is $x - x^2$, largest at $x_1 = 1/2$, where
$M_{\det} = 1/4$.

* The levels $x \le 1$ are self-sustaining ($f(x) \ge 1$), so $r_s = 1$; the level $3/2$ is not.
* The threshold policy at $1/2$ has the stationary law concentrated at $3/4$, and its expected yield
  is $M_{\det} = 1/4$, both directly and through the theorem.
* Constant effort with $\theta = 1/4$ has the stationary law concentrated at $8/9$ and yields
  $2/9$, which the theorem bounds by $M_{\det}$.
* The threshold policy at $3/2$, which is not self-sustaining, has the stationary law concentrated
  at $1$. The theorem gives that its expected yield exceeds its deterministic yield, which is
  $\bar G(3/2) = -3/4$.

**A fair coin.** In a good year growth is multiplied by $3/2$, in a bad one by $1/2$, each with
probability $1/2$: $f(x, \xi) = 2 (2 - x) z(\xi)$ with $\mathbb{E} z = 1$, so
$\bar F(x) = 2 x (2 - x)$, which is strictly concave.

* The law with mass $1/2$ at $3/4$ and at $9/4$ is stationary for constant effort with
  $\theta = 1/3$: the next return is $(3/2) z(\xi)$ whichever of the two the return is. The
  theorem gives that its yield is below $\theta \hat y = 5/8$, what that policy yields in the
  averaged model; computed directly, the yield is $1/2$.
* The same law is stationary for the threshold policy at the self-sustaining level $1/2$. The
  theorem gives its expected yield as $\bar G(1/2)$ and a positive value of its variance formula
  $w^2 (\mathbb{E} f(w, \xi)^2 - \bar f(w)^2)$ at $w = 1/2$; computed directly, the yield and
  $\bar G(1/2)$ are both $1$, and the formula's value is $9/16$.
-/

namespace DomainsTest.Biology.Ecology.StochasticHarvestMSY

open MeasureTheory Domains.Biology.Ecology.StochasticHarvestMSY
open MeasureTheory.Measure (dirac)
open scoped ENNReal

/-! ### No noise -/

-- The growth factor `2 - x`; the environment is the single point of `Unit`.
private def growth (x : ℝ) (_ : Unit) : ℝ := 2 - x

private theorem yield_growth (x : ℝ) : equilibriumYield (dirac ()) growth x = x - x ^ 2 := by
  simp [equilibriumYield, meanReturn, meanGrowth, growth]; ring

-- The equilibrium yield is largest at `1/2`, where it is `1/4`.
private theorem yield_le_half (x : ℝ) : equilibriumYield (dirac ()) growth x ≤
    equilibriumYield (dirac ()) growth (1 / 2) := by
  rw [yield_growth, yield_growth]; nlinarith [sq_nonneg (x - 1 / 2)]

example : equilibriumYield (dirac ()) growth (1 / 2) = 1 / 4 := by norm_num [yield_growth]

-- A level is self-sustaining exactly when it is at most `1`.
private theorem selfSustaining_iff (x : ℝ) : IsSelfSustaining (dirac ()) growth x ↔ x ≤ 1 := by
  simp only [IsSelfSustaining, ae_dirac_eq, Filter.eventually_pure, growth]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

example : ¬ IsSelfSustaining (dirac ()) growth (3 / 2) := by
  rw [selfSustaining_iff]; norm_num

-- The threshold policy at `1/2`: from the return `3/4` it harvests `1/4`, and the escapement `1/2`
-- grows back to `1/2 · 3/2 = 3/4`.
private theorem stationary_threshold :
    IsStationaryLaw (dirac ()) growth (thresholdHarvest (1 / 2)) (dirac (3 / 4)) := by
  refine ⟨inferInstance, aemeasurable_dirac.mono_measure (by rw [Measure.dirac_prod_dirac]), ?_⟩
  rw [Measure.dirac_prod_dirac, Measure.map_dirac]
  norm_num [harvestStep, escapement, thresholdHarvest, growth]

example : ∫ y, thresholdHarvest (1 / 2) y ∂(dirac (3 / 4 : ℝ)) = 1 / 4 := by
  norm_num [integral_dirac, thresholdHarvest]

-- The theorem's threshold item gives the same yield, `Ḡ(1/2)`.
example : ∫ y, thresholdHarvest (1 / 2) y ∂(dirac (3 / 4 : ℝ)) =
    equilibriumYield (dirac ()) growth (1 / 2) :=
  ((expected_yield_le_deterministic_msy growth).2.2.1 (1 / 2) _ (by norm_num)
    stationary_threshold (by norm_num [ae_dirac_eq]) ((selfSustaining_iff _).2 (by norm_num))
    (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top)).1

-- Constant effort `θ = 1/4`: the escapement `3/4 · 8/9 = 2/3` grows back to `2/3 · 4/3 = 8/9`.
private theorem stationary_effort :
    IsStationaryLaw (dirac ()) growth (fun y => 1 / 4 * y) (dirac (8 / 9)) := by
  refine ⟨inferInstance, aemeasurable_dirac.mono_measure (by rw [Measure.dirac_prod_dirac]), ?_⟩
  rw [Measure.dirac_prod_dirac, Measure.map_dirac]
  norm_num [harvestStep, escapement, growth]

-- Its yield `2/9` is at most the deterministic maximum sustainable yield `Ḡ(1/2) = 1/4`.
example : ∫ y, 1 / 4 * y ∂(dirac (8 / 9 : ℝ)) ≤
    equilibriumYield (dirac ()) growth (1 / 2) :=
  ((expected_yield_le_deterministic_msy growth).1 (fun y => 1 / 4 * y) _ (1 / 2)
    stationary_effort (fun y hy => ⟨by positivity, by linarith⟩) (by norm_num [ae_dirac_eq])
    (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top) fun x _ => yield_le_half x).1

example : ∫ y, 1 / 4 * y ∂(dirac (8 / 9 : ℝ)) = 2 / 9 := by norm_num [integral_dirac]

-- The threshold `3/2` is not self-sustaining: from the return `1` the escapement `1` grows back to
-- `1 · 1 = 1`, and nothing is harvested.
private theorem stationary_high_threshold :
    IsStationaryLaw (dirac ()) growth (thresholdHarvest (3 / 2)) (dirac 1) := by
  refine ⟨inferInstance, aemeasurable_dirac.mono_measure (by rw [Measure.dirac_prod_dirac]), ?_⟩
  rw [Measure.dirac_prod_dirac, Measure.map_dirac]
  norm_num [harvestStep, escapement, thresholdHarvest, growth]

-- Its yield `0` exceeds the deterministic yield `Ḡ(3/2) = -3/4`.
example : equilibriumYield (dirac ()) growth (3 / 2) <
    ∫ y, thresholdHarvest (3 / 2) y ∂(dirac (1 : ℝ)) :=
  (expected_yield_le_deterministic_msy growth).2.2.2 (3 / 2) 1 (1 / 2) _ (by norm_num)
    stationary_high_threshold (integrable_dirac eNorm_lt_top)
    ⟨(selfSustaining_iff _).2 le_rfl, fun x hx => (selfSustaining_iff x).1 hx⟩
    (by norm_num [ae_dirac_eq]) (by rw [selfSustaining_iff]; norm_num)
    (fun x hx => (selfSustaining_iff x).2 hx.2) ((selfSustaining_iff _).2 (by norm_num))
    fun a ha b hb hab => by
      rw [yield_growth, yield_growth]
      simp only [Set.mem_Ici] at ha hb
      nlinarith

example : equilibriumYield (dirac ()) growth (3 / 2) = -3 / 4 := by norm_num [yield_growth]

/-! ### A fair coin -/

-- The environment is `true` (a good year) or `false` (a bad one) with probability `1/2` each.
private noncomputable def goodBad : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • dirac true + (2⁻¹ : ℝ≥0∞) • dirac false

private instance isProbabilityMeasure_goodBad : IsProbabilityMeasure goodBad where
  measure_univ := by
    simp only [goodBad, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ENNReal.inv_two_add_inv_two]

-- The growth multiplier of the year, of mean `1`.
private noncomputable def noise (ξ : Bool) : ℝ := if ξ then 3 / 2 else 1 / 2

-- The growth factor `2 (2 - x)` times the multiplier of the year.
private noncomputable def noisyGrowth (x : ℝ) (ξ : Bool) : ℝ := 2 * (2 - x) * noise ξ

-- An average over the environment weighs the good and the bad year by `1/2` each.
private theorem integral_goodBad (g : Bool → ℝ) :
    ∫ ξ, g ξ ∂goodBad = (g true + g false) / 2 := by
  rw [integral_fintype .of_finite, Fintype.sum_bool]
  simp [goodBad, measureReal_def]
  ring

-- The averaged model: the mean return is `2 x (2 - x)`.
private theorem meanReturn_noisy (x : ℝ) : meanReturn goodBad noisyGrowth x = 2 * x * (2 - x) := by
  simp only [meanReturn, meanGrowth, integral_goodBad, noisyGrowth, noise]
  norm_num
  ring

-- Half of the returns are `3/4` and half `9/4`.
private noncomputable def twoPoint : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • dirac (3 / 4) + (2⁻¹ : ℝ≥0∞) • dirac (9 / 4)

private instance isProbabilityMeasure_twoPoint : IsProbabilityMeasure twoPoint :=
  ⟨by simp [twoPoint, ENNReal.inv_two_add_inv_two]⟩

-- Every function is integrable for the two-point law, and its integral is the average of the two
-- values.
private theorem integrable_twoPoint {g : ℝ → ℝ} : Integrable g twoPoint := by
  rw [twoPoint, integrable_add_measure, integrable_smul_measure (by norm_num) (by simp),
    integrable_smul_measure (by norm_num) (by simp)]
  exact ⟨integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top⟩

private theorem integral_twoPoint (g : ℝ → ℝ) :
    ∫ y, g y ∂twoPoint = (g (3 / 4) + g (9 / 4)) / 2 := by
  have h := integral_add_measure (f := g) (integrable_twoPoint (g := g)).left_of_add_measure
    (integrable_twoPoint (g := g)).right_of_add_measure
  simp only [integral_smul_measure, integral_dirac] at h
  rw [twoPoint, h]
  norm_num
  ring

-- Two quarters of the mass land at each of the two returns.
private theorem quarters (m : Measure ℝ) :
    (2⁻¹ : ℝ≥0∞) • (2⁻¹ : ℝ≥0∞) • m + (2⁻¹ : ℝ≥0∞) • (2⁻¹ : ℝ≥0∞) • m = (2⁻¹ : ℝ≥0∞) • m := by
  rw [← smul_add, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

-- From `3/4` and from `9/4` alike, the next return is `3/2` times the multiplier of the year: under
-- constant effort `θ = 1/3` the escapements are `1/2` and `3/2`, where the mean return is `3/2`.
private theorem stationary_noisy_effort :
    IsStationaryLaw goodBad noisyGrowth (fun y => 1 / 3 * y) twoPoint := by
  have hm : Measurable fun p : ℝ × Bool =>
      harvestStep noisyGrowth (fun y => 1 / 3 * y) p.1 p.2 := by
    have : Measurable noise := measurable_of_finite _
    unfold harvestStep escapement noisyGrowth
    fun_prop
  refine ⟨inferInstance, hm.aemeasurable, ?_⟩
  simp only [twoPoint, goodBad, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.dirac_prod_dirac, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac]
  norm_num [harvestStep, escapement, noisyGrowth, noise]
  rw [quarters, quarters, add_comm]

private theorem twoPoint_not_const : ¬ ∃ c, ∀ᵐ y ∂twoPoint, y = c := by
  rintro ⟨c, hc⟩
  simp [twoPoint, ae_dirac_eq] at hc
  norm_num [← hc.1] at hc

-- The mean return `2 x (2 - x)` is strictly concave: the chord lies below it by `2 a b (x - y)²`.
private theorem strictConcaveOn_meanReturn :
    StrictConcaveOn ℝ (Set.Ici 0) (meanReturn goodBad noisyGrowth) := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hgap : 2 * x * (2 - x) * a + 2 * y * (2 - y) * b + 2 * a * b * (x - y) ^ 2 =
      2 * (a * x + b * y) * (2 - (a * x + b * y)) := by
    obtain rfl : b = 1 - a := by linarith
    ring
  have hpos : 0 < 2 * a * b * (x - y) ^ 2 := by
    have : 0 < (x - y) ^ 2 := by positivity
    positivity
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, meanReturn_noisy, meanReturn_noisy,
    meanReturn_noisy]
  linarith

-- Constant effort `θ = 1/3` yields less than its deterministic yield `θ ŷ = 1/3 · 15/8`.
example : ∫ y, 1 / 3 * y ∂twoPoint < 1 / 3 * (15 / 8) :=
  (expected_yield_le_deterministic_msy noisyGrowth (ν := goodBad)).2.1 (1 / 3) (15 / 8) twoPoint
    (by norm_num) (by norm_num) stationary_noisy_effort (by simp [twoPoint, ae_dirac_eq]; norm_num)
    integrable_twoPoint twoPoint_not_const strictConcaveOn_meanReturn (by norm_num)
    (by rw [meanReturn_noisy]; norm_num)

example : ∫ y, 1 / 3 * y ∂twoPoint = 1 / 2 := by
  rw [integral_twoPoint]; norm_num

-- The threshold policy at the self-sustaining level `1/2` leaves `1/2` from both returns.
private theorem stationary_noisy_threshold :
    IsStationaryLaw goodBad noisyGrowth (thresholdHarvest (1 / 2)) twoPoint := by
  have hm : Measurable fun p : ℝ × Bool =>
      harvestStep noisyGrowth (thresholdHarvest (1 / 2)) p.1 p.2 := by
    have : Measurable noise := measurable_of_finite _
    unfold harvestStep escapement noisyGrowth thresholdHarvest
    fun_prop
  refine ⟨inferInstance, hm.aemeasurable, ?_⟩
  simp only [twoPoint, goodBad, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.dirac_prod_dirac, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac]
  norm_num [harvestStep, escapement, noisyGrowth, noise, thresholdHarvest]
  rw [quarters, quarters, add_comm]

-- The theorem gives the mean yield `Ḡ(1/2) = 1` and a positive variance.
example : ∫ y, thresholdHarvest (1 / 2) y ∂twoPoint = equilibriumYield goodBad noisyGrowth (1 / 2) ∧
    0 < (1 / 2 : ℝ) ^ 2 * (∫ ξ, noisyGrowth (1 / 2) ξ ^ 2 ∂goodBad -
      meanGrowth goodBad noisyGrowth (1 / 2) ^ 2) := by
  have h := (expected_yield_le_deterministic_msy noisyGrowth (ν := goodBad)).2.2.1 (1 / 2) twoPoint
    (by norm_num) stationary_noisy_threshold (by simp [twoPoint, ae_dirac_eq]; norm_num)
    (by norm_num [IsSelfSustaining, goodBad, ae_dirac_eq, noisyGrowth, noise])
    .of_finite .of_finite
  refine ⟨h.1, h.2.2 (by norm_num) ?_⟩
  rintro ⟨c, hc⟩
  simp [goodBad, ae_dirac_eq, noisyGrowth, noise] at hc
  norm_num [← hc.1] at hc

example : ∫ y, thresholdHarvest (1 / 2) y ∂twoPoint = 1 ∧
    equilibriumYield goodBad noisyGrowth (1 / 2) = 1 := by
  rw [integral_twoPoint, equilibriumYield, meanReturn_noisy]
  norm_num [thresholdHarvest]

example : (1 / 2 : ℝ) ^ 2 * (∫ ξ, noisyGrowth (1 / 2) ξ ^ 2 ∂goodBad -
    meanGrowth goodBad noisyGrowth (1 / 2) ^ 2) = 9 / 16 := by
  rw [meanGrowth, integral_goodBad, integral_goodBad]
  norm_num [noisyGrowth, noise]

end DomainsTest.Biology.Ecology.StochasticHarvestMSY
