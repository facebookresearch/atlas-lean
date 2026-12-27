/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.InfiniteSitesDivergenceUncertainty
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for infinite-sites widths

With equal prior fossil masses at ages 1 and 2 and an independent clock rate in `{1, 2}`,
conditioning on `rate * age = 2` leaves the two outcomes `(2, 1)` and `(1, 2)`.
Thus their posterior age masses equal the prior probabilities of rates 2 and 1, respectively.
The two tests distinguish a genuinely positive width from a zero central width despite residual
variation. Neither example changes the fossil calibration or the observed substitution height.
-/

open MeasureTheory ProbabilityTheory Phylogenetics Set

private noncomputable def twoAges (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 2

-- Age is the first coordinate and rate the second. The product makes the priors independent;
-- only the rate prior varies. In particular its mass at rate 2 is p, not 1 - p.
private noncomputable def posteriorAge (p : ℝ) : Measure ℝ :=
  (cond ((twoAges (1 / 2)).prod (twoAges (1 - p))) {z : ℝ × ℝ | z.2 * z.1 = 2}).map Prod.fst

private theorem posteriorAge_eq (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    posteriorAge p = twoAges p := by
  classical
  let J := (twoAges (1 / 2)).prod (twoAges (1 - p))
  let E := {z : ℝ × ℝ | z.2 * z.1 = 2}
  let S : Measure (ℝ × ℝ) := ENNReal.ofReal p • Measure.dirac (1, 2) +
    ENNReal.ofReal (1 - p) • Measure.dirac (2, 1)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hmass : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
    rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]
    simp
  -- Exactly two atoms of the independent prior survive the observation.
  have hr : J.restrict E = ENNReal.ofReal (1 / 2) • S := by
    simp only [J, twoAges, hhalf, sub_sub_cancel, Measure.add_prod, Measure.prod_smul_left,
      Measure.dirac_prod, Measure.map_add _ _ measurable_prodMk_left,
      Measure.map_smul _ measurable_prodMk_left.aemeasurable,
      Measure.map_dirac' measurable_prodMk_left, Measure.restrict_add, Measure.restrict_smul,
      restrict_dirac]
    norm_num [E, S, smul_add]
  have he : J E = ENNReal.ofReal (1 / 2) := by
    calc
      J E = J.restrict E univ := by simp
      _ = _ := by
        rw [hr]
        simp [S]
        rw [← mul_add, hmass, mul_one]
  change (ProbabilityTheory.cond J E).map Prod.fst = twoAges p
  rw [ProbabilityTheory.cond, he, hr, smul_smul,
    ENNReal.inv_mul_cancel (by norm_num : ENNReal.ofReal (1 / 2) ≠ 0) ENNReal.ofReal_ne_top,
    one_smul]
  simp only [S, twoAges, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]

-- Both the rate-prior probability at 2 and the conditional age probability at 1 equal p.
example (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    twoAges (1 - p) {2} = ENNReal.ofReal p ∧ posteriorAge p {1} = ENNReal.ofReal p := by
  rw [posteriorAge_eq p hp]
  norm_num [twoAges, Measure.dirac_apply' _ (measurableSet_singleton _)]

private theorem twoAges_quantile (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    cdfQuantile (twoAges p) q = if q ≤ p then 1 else 2 := by
  have hp' := sub_nonneg.mpr hp.2.le
  let : IsProbabilityMeasure (twoAges p) := ⟨by
    simp [twoAges, ← ENNReal.ofReal_add hp.1.le hp']⟩
  have hF (x : ℝ) : cdf (twoAges p) x =
      (if 1 ≤ x then p else 0) + (if 2 ≤ x then 1 - p else 0) := by
    rw [cdf_eq_real, measureReal_def]
    by_cases h₁ : (1 : ℝ) ≤ x <;> by_cases h₂ : (2 : ℝ) ≤ x <;>
      simp [twoAges, Measure.dirac_apply' _ measurableSet_Iic, h₁, h₂,
        ENNReal.toReal_add, hp.1.le, hp']
  have he (x : ℝ) : cdfQuantile (twoAges p) q ≤ x ↔ (if q ≤ p then 1 else 2 : ℝ) ≤ x := by
    rw [cdfQuantile_le_iff _ hq, hF]
    have := hq.1
    have := hq.2
    split_ifs <;> constructor <;> intro h <;> linarith
  exact le_antisymm ((he _).2 le_rfl) ((he _).1 le_rfl)

private theorem twoAges_integral (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ t, f t ∂twoAges p) = p * f 1 + (1 - p) * f 2 := by
  have hi (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  rw [twoAges, integral_add_measure ((hi 1).smul_measure ENNReal.ofReal_ne_top)
    ((hi 2).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, hp.1.le, sub_nonneg.mpr hp.2.le]

private theorem twoAges_mean (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫ t, t ∂twoAges p) = 2 - p := by
  rw [twoAges_integral p hp (fun t ↦ t)]
  ring

-- Change only P(rate = 2) in the joint model, keeping the fossil prior and event fixed.
example : equalTailedWidth95 (posteriorAge (1 / 2)) / (∫ t, t ∂posteriorAge (1 / 2)) = 2 / 3 ∧
    equalTailedWidth95 (posteriorAge (3 / 4)) / (∫ t, t ∂posteriorAge (3 / 4)) = 4 / 5 := by
  constructor
  all_goals
    rw [posteriorAge_eq _ (by norm_num)]
    unfold equalTailedWidth95
    rw [twoAges_quantile _ _ (by norm_num) (by norm_num),
      twoAges_quantile _ _ (by norm_num) (by norm_num), twoAges_mean _ (by norm_num)]
    norm_num

-- On the very same posterior both quantiles are 1, but the second centered moment is positive.
example : equalTailedWidth95 (posteriorAge (99 / 100)) = 0 ∧
    variance id (posteriorAge (99 / 100)) = 99 / 10000 ∧
    0 < variance id (posteriorAge (99 / 100)) := by
  rw [posteriorAge_eq _ (by norm_num)]
  have hv : variance id (twoAges (99 / 100)) = 99 / 10000 := by
    rw [variance_eq_integral aemeasurable_id]
    simp only [id_eq]
    rw [twoAges_mean _ (by norm_num), twoAges_integral _ (by norm_num)]
    norm_num
  refine ⟨?_, hv, by rw [hv]; norm_num⟩
  unfold equalTailedWidth95
  rw [twoAges_quantile _ _ (by norm_num) (by norm_num),
    twoAges_quantile _ _ (by norm_num) (by norm_num)]
  norm_num

-- Two internal nodes with substitution heights 1 and 1/2 share an unknown rate.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ) (hT : Integrable T μ) (hp : ∀ ω, 0 < T ω) :
    equalTailedWidth95 (μ.map (fun ω ↦ T ω / 2)) = equalTailedWidth95 (μ.map T) / 2 := by
  let d : Bool → ℝ := fun b ↦ if b then 1 else 1 / 2
  let age : Bool → Ω → ℝ := fun b ω ↦ if b then T ω else T ω / 2
  have hd : ∀ b, 0 < d b := by intro b; cases b <;> norm_num [d]
  have hclock : ∀ᵐ ω ∂μ, 0 < (T ω)⁻¹ ∧ ∀ b, (T ω)⁻¹ * age b ω = d b := by
    filter_upwards with ω
    refine ⟨inv_pos.mpr (hp ω), ?_⟩
    intro b
    cases b <;> simp [d, age, ← mul_div_assoc, (hp ω).ne']
  have h := ((strictClock_infiniteSites μ true d (fun ω ↦ (T ω)⁻¹) age hd hclock hT).2.2 false).2.1
  simpa [d, age, div_eq_mul_inv, mul_comm] using h

-- Fixed rooted branch lengths (2,1,1,1) need not fix relative ages under a relaxed clock:
-- on the same three-tip tree, the cherry can have any age t strictly between 0 and root age 2.
example (t : ℝ) (ht : 0 < t) (ht' : t < 2) :
    ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a * 2 = 2 ∧ b * (2 - t) = 1 ∧ c * t = 1 ∧ d * t = 1 := by
  have h := sub_pos.mpr ht'
  exact ⟨1, (2 - t)⁻¹, t⁻¹, t⁻¹, one_pos, inv_pos.mpr h, inv_pos.mpr ht, inv_pos.mpr ht,
    one_mul _, inv_mul_cancel₀ h.ne', inv_mul_cancel₀ ht.ne', inv_mul_cancel₀ ht.ne'⟩
