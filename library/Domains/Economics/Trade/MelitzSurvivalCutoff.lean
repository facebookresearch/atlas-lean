/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Trade.MelitzIndustryEquilibrium

/-!
# The survival cutoff in a closed Melitz sector

A firm pays an entry cost fE to draw productivity φ and a fixed cost f to produce.
Both costs are positive and measured in input units. Take an input price w > 0 and
elasticity σ > 1. The productivity law G has a density that vanishes on (−∞, 0] and
a finite moment of order σ − 1.

At a positive cutoff c, let J(c) integrate (φ/c)^(σ−1) − 1 over [c, ∞) against G.
The cutoff and normalized demand B/w are determined by f J(c) = fE and B/w = f c^(1−σ).
The relevant strict decrease of J is confined to cutoffs with positive probability above
them. For a bounded distribution, J can vanish on an entire upper interval.

## References

* [M. J. Melitz and S. J. Redding, *Heterogeneous firms and trade* (§3, p. 9, (3)–(4),
  and §4.1, p. 10, (5) and the following discussion)][melitz2014heterogeneous].
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology
open WantedExt.Economics.MelitzIndustryEquilibriumWanted

namespace Domains.Economics.Trade.MelitzSurvivalCutoff

/-! ## Zero profit and free entry -/

/-- For elasticity `σ > 1`, a productivity law `G` and cutoff `c > 0`, the expected
operating surplus in units of fixed cost after imposing zero profit at the cutoff.
Firms below the cutoff contribute zero. The integral uses the original law of entrants.

Source: [M. J. Melitz and S. J. Redding, *Heterogeneous firms and trade* (§4.1, p. 10,
(5))][melitz2014heterogeneous]. -/
@[expose] public noncomputable def entryIntegral (σ : ℝ) (G : Measure ℝ) (c : ℝ) : ℝ :=
  ∫ φ in Ici c, ((φ / c) ^ (σ - 1) - 1) ∂G

variable {G : Measure ℝ} {σ c w f fE B : ℝ}

/-- At positive input price and cutoff, the zero-profit and free-entry equations for
operating profit `B φ^(σ−1) − w f` are equivalent to the cutoff equation and a formula
for normalized demand `B/w`. The converse and the reduction for arbitrary measures
with the real Bochner integral convention are derived here.

Source: [M. J. Melitz and S. J. Redding, *Heterogeneous firms and trade* (§3, p. 9,
(3)–(4) and §4.1, p. 10, (5) and the next paragraph)][melitz2014heterogeneous]. -/
public theorem entry_conditions_iff (hw : 0 < w) (hc : 0 < c) :
    (B * c ^ (σ - 1) = w * f ∧ (∫ φ in Ici c, melitzProfit B w f σ φ ∂G) = w * fE) ↔
      f * entryIntegral σ G c = fE ∧ B / w = f * c ^ (1 - σ) := by
  have hp := (Real.rpow_pos_of_pos hc (σ - 1)).ne'
  have hz : B * c ^ (σ - 1) = w * f ↔ B / w = f * c ^ (1 - σ) := by
    rw [← neg_sub σ 1, Real.rpow_neg hc.le, ← div_eq_mul_inv,
      div_eq_div_iff hw.ne' hp, mul_comm f w]
  have he (h : B * c ^ (σ - 1) = w * f) :
      (∫ φ in Ici c, melitzProfit B w f σ φ ∂G) = w * (f * entryIntegral σ G c) := by
    rw [← mul_assoc, entryIntegral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with φ hφ
    rw [melitzProfit, Real.div_rpow (hc.le.trans hφ) hc.le, mul_sub, mul_one, ← h,
      mul_assoc B, ← mul_div_assoc, mul_div_cancel_left₀ _ hp]
  constructor
  · rintro ⟨h, hE⟩
    rw [he h] at hE
    exact ⟨mul_left_cancel₀ hw.ne' hE, hz.mp h⟩
  · rintro ⟨hE, h⟩
    exact ⟨hz.mpr h, by rw [he (hz.mpr h), hE]⟩

/-! ## Surplus before division by the cutoff power

Keeping the unscaled surplus finite and continuous at zero allows its value there to
control both limits of the entry integral.
-/

private noncomputable def poweredSurplus (σ : ℝ) (G : Measure ℝ) (c : ℝ) : ℝ :=
  ∫ φ, max (φ ^ (σ - 1) - c ^ (σ - 1)) 0 ∂G

private lemma entryIntegral_eq_surplus_div (hp : 0 < σ - 1) (hc : 0 < c)
    (hφ : ∀ᵐ φ ∂G, 0 < φ) :
    entryIntegral σ G c = poweredSurplus σ G c / c ^ (σ - 1) := by
  rw [entryIntegral, ← integral_indicator measurableSet_Ici, poweredSurplus, ← integral_div]
  apply integral_congr_ae
  filter_upwards [hφ] with φ hpos
  by_cases h : c ≤ φ
  · rw [indicator_of_mem (mem_Ici.mpr h), Real.div_rpow hpos.le hc.le,
      max_eq_left (sub_nonneg.mpr (Real.rpow_le_rpow hc.le h hp.le)), sub_div,
      div_self (Real.rpow_pos_of_pos hc _).ne']
  · rw [indicator_of_notMem (mt mem_Ici.mp h),
      max_eq_right (sub_nonpos.mpr (Real.rpow_le_rpow hpos.le (lt_of_not_ge h).le hp.le)),
      zero_div]

private lemma poweredSurplus_nonneg (σ : ℝ) (G : Measure ℝ) (c : ℝ) :
    0 ≤ poweredSurplus σ G c :=
  integral_nonneg fun _ => le_max_right _ _

private lemma poweredSurplus_integrable [IsProbabilityMeasure G]
    (hm : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G) (c : ℝ) :
    Integrable (fun φ : ℝ => max (φ ^ (σ - 1) - c ^ (σ - 1)) 0) G :=
  (hm.sub (integrable_const _)).pos_part

private lemma poweredSurplus_antitone [IsProbabilityMeasure G] (hp : 0 < σ - 1)
    (hm : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G) :
    AntitoneOn (poweredSurplus σ G) (Ici 0) := by
  intro a ha b _ hab
  apply integral_mono (poweredSurplus_integrable hm b) (poweredSurplus_integrable hm a)
  intro φ
  exact max_le_max (sub_le_sub_left (Real.rpow_le_rpow ha hab hp.le) _) le_rfl

private lemma poweredSurplus_continuousOn [IsProbabilityMeasure G] (hp : 0 < σ - 1)
    (hm : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G) :
    ContinuousOn (poweredSurplus σ G) (Ici 0) := by
  refine continuousOn_of_dominated
    (F := fun c φ : ℝ => max (φ ^ (σ - 1) - c ^ (σ - 1)) 0)
    (fun c _ => (poweredSurplus_integrable hm c).aestronglyMeasurable) ?_ hm.norm ?_
  · intro c hc
    refine ae_of_all _ fun φ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le ((sub_le_self _ (Real.rpow_nonneg hc _)).trans (le_abs_self _)) (abs_nonneg _)
  · exact ae_of_all _ fun φ =>
      ((continuous_const.sub (Real.continuous_rpow_const hp.le)).max continuous_const).continuousOn

private lemma poweredSurplus_pos [IsProbabilityMeasure G] (hp : 0 < σ - 1)
    (hφ : ∀ᵐ φ ∂G, 0 < φ) (hm : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G)
    (hc : 0 ≤ c) :
    0 < poweredSurplus σ G c ↔ G (Iic c) < 1 := by
  have hs : Function.support (fun φ : ℝ => max (φ ^ (σ - 1) - c ^ (σ - 1)) 0) =ᵐ[G] Ioi c := by
    filter_upwards [hφ] with φ hpos
    change max (φ ^ (σ - 1) - c ^ (σ - 1)) 0 ≠ 0 ↔ c < φ
    constructor
    · intro h
      exact lt_of_not_ge fun hle =>
        h (max_eq_right (sub_nonpos.mpr (Real.rpow_le_rpow hpos.le hle hp.le)))
    · intro h
      exact ((sub_pos.mpr (Real.rpow_lt_rpow hc h hp)).trans_le (le_max_left _ _)).ne'
  rw [poweredSurplus, integral_pos_iff_support_of_nonneg
    (f := fun φ : ℝ => max (φ ^ (σ - 1) - c ^ (σ - 1)) 0)
    (fun _ => le_max_right _ _) (poweredSurplus_integrable hm c), measure_congr hs,
    ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, tsub_pos_iff_lt]

/-- Let `σ > 1` and let the productivity law `G` assign probability one to positive
values with finite moment of order `σ−1`. On positive cutoffs the expected relative
surplus `J` is continuous and nonincreasing. It is positive exactly where the cumulative
probability is below one, and strictly smaller at any larger cutoff in that case.
Its limits are infinity at zero from the right and zero at infinity.

Source: [M. J. Melitz and S. J. Redding, *Heterogeneous firms and trade* (§4.1, p. 10,
the paragraph after (5))][melitz2014heterogeneous] for monotonicity and the limits.
Continuity and the precise strictness criterion are derived here, allowing atoms. -/
public theorem entryIntegral_properties [IsProbabilityMeasure G] (hσ : 1 < σ)
    (hφ : ∀ᵐ φ ∂G, 0 < φ) (hm : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G) :
    ContinuousOn (entryIntegral σ G) (Ioi 0) ∧
    AntitoneOn (entryIntegral σ G) (Ioi 0) ∧
    (∀ a : ℝ, 0 < a → (0 < entryIntegral σ G a ↔ G (Iic a) < 1)) ∧
    (∀ a b : ℝ, 0 < a → a < b → G (Iic a) < 1 → entryIntegral σ G b < entryIntegral σ G a) ∧
    Tendsto (entryIntegral σ G) (𝓝[>] 0) atTop ∧
    Tendsto (entryIntegral σ G) atTop (𝓝 0) := by
  have hp := sub_pos.mpr hσ
  have hs := poweredSurplus_continuousOn hp hm
  have hanti := poweredSurplus_antitone hp hm
  have heq (a : ℝ) (ha : 0 < a) := entryIntegral_eq_surplus_div hp ha hφ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : ContinuousOn (fun a : ℝ => poweredSurplus σ G a / a ^ (σ - 1)) (Ioi 0) :=
      (hs.mono Ioi_subset_Ici_self).div (Real.continuous_rpow_const hp.le).continuousOn
        fun a ha => (Real.rpow_pos_of_pos ha _).ne'
    exact hd.congr fun a ha => heq a ha
  · intro a ha b hb hab
    change 0 < a at ha
    change 0 < b at hb
    rw [heq a ha, heq b hb]
    exact (div_le_div_of_nonneg_right (hanti ha.le hb.le hab)
      (Real.rpow_nonneg hb.le _)).trans
        (div_le_div_of_nonneg_left (poweredSurplus_nonneg σ G a) (Real.rpow_pos_of_pos ha _)
          (Real.rpow_le_rpow ha.le hab hp.le))
  · intro a ha
    rw [heq a ha, lt_div_iff₀ (Real.rpow_pos_of_pos ha _), zero_mul,
      poweredSurplus_pos hp hφ hm ha.le]
  · intro a b ha hab htail
    have hb := ha.trans hab
    rw [heq a ha, heq b hb]
    exact (div_le_div_of_nonneg_right (hanti ha.le hb.le hab.le)
      (Real.rpow_nonneg hb.le _)).trans_lt
        (div_lt_div_of_pos_left ((poweredSurplus_pos hp hφ hm ha.le).mpr htail)
          (Real.rpow_pos_of_pos ha _) (Real.rpow_lt_rpow ha.le hab hp))
  · have hzero : G (Iic 0) = 0 := by simpa only [ae_iff, not_lt, Iic] using hφ
    have hpos : 0 < poweredSurplus σ G 0 :=
      (poweredSurplus_pos hp hφ hm le_rfl).mpr (hzero.trans_lt zero_lt_one)
    have hlim : Tendsto (poweredSurplus σ G) (𝓝[>] 0) (𝓝 (poweredSurplus σ G 0)) :=
      (hs 0 le_rfl).mono Ioi_subset_Ici_self
    refine (hlim.pos_mul_atTop hpos (tendsto_rpow_neg_nhdsGT_zero
      (neg_lt_zero.mpr hp))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    change 0 < a at ha
    rw [heq a ha, Real.rpow_neg ha.le, div_eq_mul_inv]
  · have hb : ∀ᶠ a in atTop, poweredSurplus σ G a ≤ poweredSurplus σ G 0 := by
      filter_upwards [eventually_ge_atTop 0] with a ha
      exact hanti le_rfl ha ha
    refine (tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall (poweredSurplus_nonneg σ G)) hb (tendsto_rpow_atTop hp)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    exact (heq a ha).symm

/-! ## Selection and market size -/

/-- In the closed Melitz sector take positive fixed production and entry costs, elasticity
above one and a productivity distribution with Lebesgue density zero on nonpositive
productivities and finite moment of order `σ−1`. There is exactly one pair consisting of
a positive cutoff and normalized demand that solves the reduced entry equations.

Source: [M. J. Melitz and S. J. Redding, *Heterogeneous firms and trade* (§4.1, p. 10,
(5) and the paragraph after it)][melitz2014heterogeneous]. -/
public theorem survival_cutoff [IsProbabilityMeasure G] (hσ : 1 < σ) (hf : 0 < f)
    (hfE : 0 < fE) (g : ℝ → ℝ≥0∞) (hgm : AEMeasurable g volume)
    (hG : G = volume.withDensity g) (hg : ∀ φ : ℝ, φ ≤ 0 → g φ = 0)
    (hm : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G) :
    ∃! z : ℝ × ℝ, 0 < z.1 ∧ f * entryIntegral σ G z.1 = fE ∧ z.2 = f * z.1 ^ (1 - σ) := by
  have hφ : ∀ᵐ φ ∂G, 0 < φ := by
    rw [hG, ae_withDensity_iff' hgm]
    exact ae_of_all _ fun φ h => lt_of_not_ge fun hle => h (hg φ hle)
  obtain ⟨hcont, _, hpos, hstrict, hleft, hright⟩ := entryIntegral_properties hσ hφ hm
  have ht := div_pos hfE hf
  have hnear : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, hja⟩ := (hnear.and (hleft.eventually (eventually_gt_atTop (fE / f)))).exists
  obtain ⟨b, hab, hjb⟩ := ((eventually_gt_atTop a).and (hright.eventually (gt_mem_nhds ht))).exists
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  obtain ⟨c, hc, hJ⟩ := intermediate_value_Icc' hab.le (hcont.mono hsub)
    (show fE / f ∈ Icc (entryIntegral σ G b) (entryIntegral σ G a) from ⟨hjb.le, hja.le⟩)
  have hc' : 0 < c := hsub hc
  have hroot (d : ℝ) : f * entryIntegral σ G d = fE ↔ entryIntegral σ G d = fE / f := by
    rw [eq_div_iff hf.ne', mul_comm f]
  refine ⟨(c, f * c ^ (1 - σ)), ⟨hc', (hroot c).mpr hJ, rfl⟩, ?_⟩
  rintro ⟨d, v⟩ ⟨hd, he, hv⟩
  have hd' := (hroot d).mp he
  have heq : d = c := by
    rcases lt_trichotomy d c with h | h | h
    · have hs := hstrict d c hd h ((hpos d hd).mp (ht.trans_eq hd'.symm))
      exact (hs.ne (hJ.trans hd'.symm)).elim
    · exact h
    · have hs := hstrict c d hc' h ((hpos c hc').mp (ht.trans_eq hJ.symm))
      exact (hs.ne (hd'.trans hJ.symm)).elim
  exact Prod.ext heq (hv.trans (congrArg (fun x : ℝ => f * x ^ (1 - σ)) heq))

/-- Two closed-sector equilibria with the same positive costs, elasticity above one and
productivity law have the same positive cutoff and the same demand shifter divided by
the input price. The law has a density vanishing on nonpositive values and finite
moment of order `σ−1`. Both input prices and cutoffs are positive. Expenditures, input
supplies and price indices need not coincide.

Source: [M. J. Melitz and S. J. Redding, *Heterogeneous firms and trade* (§4.1, p. 10,
the discussion after (5) and the last paragraph)][melitz2014heterogeneous]. -/
public theorem cutoff_independent_of_market_size [IsProbabilityMeasure G]
    (hσ : 1 < σ) (hf : 0 < f) (hfE : 0 < fE) (g : ℝ → ℝ≥0∞) (hgm : AEMeasurable g volume)
    (hG : G = volume.withDensity g) (hg : ∀ φ : ℝ, φ ≤ 0 → g φ = 0)
    (hm : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G)
    {w₁ X₁ P₁ c₁ E₁ M₁ L₁ R₁ profit₁ w₂ X₂ P₂ c₂ E₂ M₂ L₂ R₂ profit₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : melitzEquilibriumConditions σ w₁ X₁ P₁ f fE G c₁ E₁ M₁ L₁ R₁ profit₁)
    (h₂ : melitzEquilibriumConditions σ w₂ X₂ P₂ f fE G c₂ E₂ M₂ L₂ R₂ profit₂) :
    c₁ = c₂ ∧
    melitzProfitShift σ w₁ (cesDemandShift X₁ P₁ σ) / w₁ =
      melitzProfitShift σ w₂ (cesDemandShift X₂ P₂ σ) / w₂ := by
  have hu := survival_cutoff hσ hf hfE g hgm hG hg hm
  have hp : (c₁, melitzProfitShift σ w₁ (cesDemandShift X₁ P₁ σ) / w₁) =
      (c₂, melitzProfitShift σ w₂ (cesDemandShift X₂ P₂ σ) / w₂) := by
    apply hu.unique
    · exact ⟨hc₁, (entry_conditions_iff hw₁ hc₁).mp ⟨h₁.2.1, h₁.2.2.1⟩⟩
    · exact ⟨hc₂, (entry_conditions_iff hw₂ hc₂).mp ⟨h₂.2.1, h₂.2.2.1⟩⟩
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end Domains.Economics.Trade.MelitzSurvivalCutoff
