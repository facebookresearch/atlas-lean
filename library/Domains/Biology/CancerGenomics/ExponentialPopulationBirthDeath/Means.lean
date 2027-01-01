/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.ChildMoments
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Tactic

/-!
# Leading coefficient of a characteristic sum

The expected population is exactly exponential. Other admissible sums have
a bounded mean error after subtracting the population times a discounted
integral of the root contribution.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν t : ℝ} {u : PMF ℕ} {χ : ℝ → Noise → ℝ}

/-- Positive lifetime rate and a binary law favoring two offspring imply
positive growth. -/
public theorem growth_pos (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    0 < growthRate a u := by
  rw [growthRate_binary hu]
  exact sub_pos.mpr (mul_lt_mul_of_pos_left
    ((ENNReal.toReal_lt_toReal (u.apply_ne_top _) (u.apply_ne_top _)).mpr hlt) ha)

/-- The discounted integral of the root mean, multiplied by the expected
number of children per unit of lifetime. -/
@[expose] public noncomputable def coefficient (a : ℝ) (u : PMF ℕ) (χ : ℝ → Noise → ℝ) : ℝ :=
  (a + growthRate a u) * ∫ x in Set.Ioi 0, exp (-(growthRate a u * x)) * avg u χ x

/-- For positive rates and binary offspring, admissible contributions are
square integrable at every age. -/
public theorem IsToll.memLp (h : IsToll a ν χ) (ha : 0 < a) (hν : 0 < ν)
    (hu : u 0 + u 2 = 1) (t : ℝ) : MemLp (χ t) 2 (noiseLaw u) := by
  refine (capacity_bound ha hν u).2.mono'
    (h.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  filter_upwards [ae_regular ha hν hu] with ω hw
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg ..)]
  exact h.bound _ _ hw

/-- The mean root capacity bounds the absolute root mean at all ages for
positive rates and binary offspring. -/
public theorem IsToll.avg_bound (h : IsToll a ν χ) (ha : 0 < a) (hν : 0 < ν)
    (hu : u 0 + u 2 = 1) (t : ℝ) : |avg u χ t| ≤ ∫ ω, capacity a ν ω ∂noiseLaw u := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((capacity_bound ha hν u).2.integrable one_le_two) ?_
  filter_upwards [ae_regular ha hν hu] with ω hw
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg ..)]
  exact h.bound _ _ hw

/-- The first moment renewal identity for positive rates, binary offspring,
and nonnegative time. -/
public theorem IsToll.renewal_eq (h : IsToll a ν χ) (ha : 0 < a) (hν : 0 < ν)
    (hu : u 0 + u 2 = 1) (t : ℝ) (ht : 0 ≤ t) :
    avg u (total a χ) t = avg u χ t + renewal a (growthRate a u) (avg u (total a χ)) t := by
  have hX := h.localSquare ha hν hu
  rw [← hX.avg_children ha hu ht, avg, avg, avg,
    ← integral_add ((h.memLp ha hν hu t).integrable one_le_two)
      ((hX.memLp_children ha t).integrable one_le_two)]
  exact integral_congr_ae ((ae_good ha hν hu).mono fun _ hw ↦ total_eq_add_children ha hw χ ht)

/-- The expected sum differs from its exponential leading term by a fixed
bound over all nonnegative times, for positive rates and a supercritical
binary offspring law. -/
public theorem IsToll.mean_error (h : IsToll a ν χ) (ha : 0 < a) (hν : 0 < ν)
    (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u) :
    ∃ B : ℝ, ∀ t ≥ 0, |avg u (total a χ) t - coefficient a u χ * exp (growthRate a u * t)| ≤ B :=
  ⟨_, fun _ ht ↦ renewal_error ha hr ht ((h.localSquare ha hν hu).interval ht).1
    (measurable_avg u h.measurable) (h.avg_bound ha hν hu) (h.renewal_eq ha hν hu)⟩

/-- At nonnegative ages, the root survives to that age with the exponential
tail probability for any offspring law and positive lifetime rate. -/
public theorem avg_living (ha : 0 < a) (u : PMF ℕ) (ht : 0 ≤ t) :
    avg u (living a) t = exp (-(a * t)) := by
  let := isProbabilityMeasure_expMeasure ha
  have hl : MeasurePreserving (fun ω ↦ lifetime a ω []) (noiseLaw u) (expMeasure a) :=
    measurePreserving_fst.comp (measurePreserving_split ha u)
  change (∫ ω, ((fun ω ↦ lifetime a ω []) ⁻¹' Set.Ioi t).indicator (1 : Noise → ℝ) ω
    ∂noiseLaw u) = _
  rw [integral_indicator_one (hl.measurable measurableSet_Ioi),
    hl.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
    expMeasure_real_Ioi_of_nonneg ha ht]

private lemma living_integral (r : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    (a + r) * (∫ x in (0 : ℝ)..t, exp (-(r * x)) * avg u (living a) x) =
      1 - exp (-((a + r) * t)) := by
  have hd : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun x ↦ -exp (-((a + r) * x)))
      ((a + r) * exp (-((a + r) * x))) x := by
    intro x _
    convert (((hasDerivAt_id' x).const_mul (a + r)).neg.exp.neg) using 1
    simp only [Pi.neg_apply]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [mul_zero, neg_zero, exp_zero] at he
  rw [← intervalIntegral.integral_const_mul, show (1 : ℝ) - exp (-((a + r) * t)) =
    -exp (-((a + r) * t)) - -1 by ring, ← he]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le ht]
  intro x hx
  dsimp only
  rw [avg_living ha _ hx.1, ← exp_add]
  ring_nf

/-- The population sum has exactly exponential mean at nonnegative times
for a positive lifetime rate and binary offspring, even at zero growth. -/
public theorem avg_total_living (ha : 0 < a) (hu : u 0 + u 2 = 1) (ht : 0 ≤ t) :
    avg u (total a (living a)) t = exp (growthRate a u * t) := by
  have h := isToll_living a 1
  rw [solve_renewal ht (((h.localSquare ha one_pos hu).interval ht).1)
    (h.renewal_eq ha one_pos hu), avg_living ha _ ht, mul_right_comm (_ + _),
    living_integral _ ha ht, sub_mul, ← exp_add]
  rw [show -((a + growthRate a u) * t) + growthRate a u * t = -(a * t) by ring]
  ring

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
