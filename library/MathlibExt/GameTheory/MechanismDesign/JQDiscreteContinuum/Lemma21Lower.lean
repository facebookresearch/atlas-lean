/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.StepE1
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.MainLemma4Threshold

/-! # Lemma 21's pointwise data below the top virtual value (Lemma 21.2)

For each threshold `y ∈ [1, φu)`, `φu = topVirtual r`, Lemma 21 needs a price `p`, a new virtual
level `φ' ≥ y`, old left CDF `Fp`, and the closed-form scalar update `Fp'` (`hlower` of
`lemma20_E1_step`). The choice here is

* `p = r(q_y)/q_y`, the price at the virtual quantile `q_y = Pr[Φ ≥ y] > 0`;
* `φ' = y`, so the condition on `(y, φ')` is vacuous;
* `Fp = 1 - s(p)` (the old left CDF at `p`) and `Fp'` the algebraic DIMINISH closed-form update
  at `Fp` (not necessarily in `[0, 1]`; identified with the new CDF only where proved).

The two integral conditions come from Main Lemma 4 at the threshold `y`
(`integral_virtualTail_threshold`), in the two forms of the comparison:

* old curve, **truncation inequality** (`integral_virtualCDF_ge`):
  `(γ - y) - (r(q_y) - y q_y) ≤ ∫_y^γ D`, since `∫_y^γ Pr[Φ ≥ x] ≤ ∫_y^∞`;
* new curve, **identity** (`integral_virtualCDF_eq_of_le`): when every virtual value is at most
  `γ`, `∫_y^γ D̄ = (γ - y) - (r̄(q̄_y) - y q̄_y)`, and `q̄_y` maximizes `r̄ - y·id`.

The link between the curves is `hlink`: `1 - Fp' ≤ s̄(p)` on `[v, Uₒ]`. It holds with equality
inside the new support (`sellQuantile_diminishCurve`) and trivially where the potential at `p` is
at most `∆` (`one_sub_formula_nonpos`); the top point `p = ū` of an atom buyer is the remaining
case. The (C2) slack at every `p ∈ [v, Uₒ]` is a premise (the slack invariant of the iteration).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

variable {r : ℝ → ℝ}

/-- The virtual CDF is one minus the virtual tail. -/
theorem virtualCDF_eq_one_sub (hr : ConcaveOn ℝ (Icc 0 1) r) (x : ℝ) :
    virtualCDF r x = 1 - (virtualLaw r).real (Ici x) := by
  unfold virtualCDF; rw [virtualLaw_real_Iio hr, virtualLaw_real_Ici hr]

/-- The virtual tail is integrable on bounded intervals above `0`. -/
theorem intervalIntegrable_virtualTail (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => (virtualLaw r).real (Ici x)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((integrableOn_virtualLaw_real_Ici hr hc).mono_set fun _ hx => lt_trans ha hx.1)

/-- For `r` concave and continuous on `[0, 1]` and `0 < y ≤ γ`, `∫ x in y..γ, virtualCDF r x =
(γ - y) - ∫ x in Ioc y γ, (virtualLaw r).real (Ici x)`. -/
theorem integral_virtualCDF_split (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    {y γ : ℝ} (hy : 0 < y) (hyγ : y ≤ γ) :
    ∫ x in y..γ, virtualCDF r x = (γ - y) - ∫ x in Ioc y γ, (virtualLaw r).real (Ici x) := by
  simp only [virtualCDF_eq_one_sub hr]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegrable_virtualTail hr hc hy hyγ), intervalIntegral.integral_const,
    intervalIntegral.integral_of_le hyγ, smul_eq_mul, mul_one]

/-- **Old-curve truncation inequality.** For `r` concave and continuous on `[0, 1]` and `0 < y ≤
γ`, putting `q = virtualQuantile r y`, `(γ - y) - (r q - y * q - r 0) ≤ ∫ x in y..γ, virtualCDF
r x`. -/
theorem integral_virtualCDF_ge (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    {y γ : ℝ} (hy : 0 < y) (hyγ : y ≤ γ) :
    (γ - y) - (r (virtualQuantile r y) - y * virtualQuantile r y - r 0) ≤
      ∫ x in y..γ, virtualCDF r x := by
  obtain ⟨hint, hid⟩ := integral_virtualTail_threshold hr hc hy
  rw [integral_virtualCDF_split hr hc hy hyγ]
  have : ∫ x in Ioc y γ, (virtualLaw r).real (Ici x) ≤ ∫ x in Ioi y, (virtualLaw r).real (Ici x) :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall Ioc_subset_Ioi_self)
  linarith

/-- **New-curve truncation identity.** For `r` concave and continuous on `[0, 1]`, `0 < y ≤ γ`,
and `rightSlope r u ≤ γ` for all `u ∈ (0, 1)`, putting `q = virtualQuantile r y`, `∫ x in y..γ,
virtualCDF r x = (γ - y) - (r q - y * q - r 0)`. -/
theorem integral_virtualCDF_eq_of_le (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) {y γ : ℝ} (hy : 0 < y) (hyγ : y ≤ γ)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ) :
    ∫ x in y..γ, virtualCDF r x =
      (γ - y) - (r (virtualQuantile r y) - y * virtualQuantile r y - r 0) := by
  obtain ⟨hint, hid⟩ := integral_virtualTail_threshold hr hc hy
  rw [integral_virtualCDF_split hr hc hy hyγ]
  have hzero : ∀ x ∈ Ioi γ, (virtualLaw r).real (Ici x) = 0 := fun x hx => by
    rw [virtualLaw_real_Ici hr]
    apply le_antisymm _ (virtualQuantile_nonneg x)
    refine csSup_le (insert_nonempty _ _) ?_
    rintro w (rfl | ⟨hw, hle⟩)
    · exact le_rfl
    · exact absurd (hle.trans (htop w hw)) (not_le.2 hx)
  have hsplit : ∫ x in Ioi y, (virtualLaw r).real (Ici x) =
      ∫ x in Ioc y γ, (virtualLaw r).real (Ici x) := by
    rw [← Ioc_union_Ioi_eq_Ioi hyγ, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hyγ)),
      setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, add_zero]
  linarith

/-- For `r` concave on `[0, 1]` and `0 ≤ x < w < 1`, `rightSlope r w ≤ slope r x w`. -/
theorem rightSlope_le_slope_left (hr : ConcaveOn ℝ (Icc 0 1) r) {x w : ℝ} (hx : 0 ≤ x)
    (hxw : x < w) (hw1 : w < 1) : rightSlope r w ≤ slope r x w := by
  have hw : w ∈ Ioo (0 : ℝ) 1 := ⟨hx.trans_lt hxw, hw1⟩
  have hi : w ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hw
  have hl := hr.neg.differentiableWithinAt_Iio_of_mem_interior hi
  have hl' : DifferentiableWithinAt ℝ r (Iio w) w := by simpa using hl.neg
  exact ((show rightSlope r w ≤ derivWithin r (Iio w) w from by
      simpa only [rightSlope, derivWithin.neg, neg_le_neg_iff] using
        hr.neg.leftDeriv_le_rightDeriv_of_mem_interior hi)).trans
    (hr.leftDeriv_le_slope ⟨hx, (hxw.trans hw1).le⟩ ⟨hw.1.le, hw1.le⟩ hxw hl')

/-- For `p > 1`, `0 < F ≤ 1`, and `pricingPotential (fun _ => F) p ≤ D`, the closed-form scalar
update `Fp' = p * F / (p * exp (-D) + (p - 1) * F * (1 - exp (-D)))` satisfies `1 - Fp' ≤ 0`
(`Fp'` is an algebraic witness, not necessarily a CDF value). -/
theorem one_sub_formula_nonpos {D p F : ℝ} (hp : 1 < p) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hD : pricingPotential (fun _ => F) p ≤ D) :
    1 - p * F / (p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D))) ≤ 0 := by
  have hodds : 0 ≤ p * ((1 - F) / F) := mul_nonneg (by linarith) (div_nonneg (by linarith) hF0.le)
  have hE : 1 + p * ((1 - F) / F) ≤ Real.exp D := by
    rw [← Real.exp_log (show 0 < 1 + p * ((1 - F) / F) by linarith)]
    exact Real.exp_le_exp.2 hD
  have hD0 : 0 ≤ D := (Real.log_nonneg (by linarith)).trans hD
  have he0 := Real.exp_pos (-D)
  have he1 : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hee : Real.exp (-D) * Real.exp D = 1 := by rw [← Real.exp_add]; simp
  have hden : 0 < p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)) := by
    have : 0 ≤ (p - 1) * F * (1 - Real.exp (-D)) :=
      mul_nonneg (mul_nonneg (by linarith) hF0.le) (by linarith)
    nlinarith
  have key : Real.exp (-D) * (F + p * (1 - F)) ≤ F := by
    have h := mul_le_mul_of_nonneg_left hE he0.le
    rw [hee] at h
    have : Real.exp (-D) * (1 + p * ((1 - F) / F)) * F = Real.exp (-D) * (F + p * (1 - F)) := by
      field_simp
    nlinarith
  rw [sub_nonpos, le_div_iff₀ hden, one_mul]
  nlinarith

/-- For concave continuous `r, rb` on `[0, 1]` with `r(0) = rb(0) = 0`, `r` maximized at
`sellQuantile r v ∈ (0, 1)` with `r (sellQuantile r v) = v * sellQuantile r v`, `vs ≤ v`, `P ≤
γ' < γ`, `rightSlope rb ≤ γ` on `(0, 1)`, every `y ∈ [1, Y0)` having `0 < virtualQuantile r y`
and `r (virtualQuantile r y) / virtualQuantile r y ≤ P`, and for every `p ∈ [v, P]` both `1 - p
* (1 - sellQuantile r p) / (p * exp (-D) + (p - 1) * (1 - sellQuantile r p) * (1 - exp (-D))) ≤
sellQuantile rb p` and `R γ + log (1 + p * sellQuantile r p / (1 - sellQuantile r p)) ≤ R p -
δs`, produces for every `y ∈ [1, Y0)` witnesses `p, φ', Fp, Fp'` satisfying `vs ≤ p ≤ γ'`, `y ≤
φ' ≤ γ`, `0 < Fp ≤ 1`, `Fp' = p * Fp / (p * exp (-D) + (p - 1) * Fp * (1 - exp (-D)))`, `(γ - y)
- (p - y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x`, `virtualCDF rb x ≤ Fp'` on `(y, φ')`, `∫ x
in φ'..γ, virtualCDF rb x ≤ (γ - φ') - (p - φ') * (1 - Fp')`, and `R γ + log (1 + p * (1 - Fp) /
Fp) ≤ R p - δs`. -/
theorem lemma21_lower_data_gen {rb : ℝ → ℝ} {v P Y0 γ γ' D vs δs : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v))
    (hrv : r (sellQuantile r v) = v * sellQuantile r v)
    (hsv : sellQuantile r v ∈ Ioo (0 : ℝ) 1) (hvs : vs ≤ v)
    (hPγ' : P ≤ γ') (hγ'γ : γ' < γ)
    (hrb : ConcaveOn ℝ (Icc 0 1) rb) (hcb : ContinuousOn rb (Icc 0 1)) (hrb0 : rb 0 = 0)
    (htopb : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope rb u ≤ γ)
    (hY0 : ∀ y ∈ Ico 1 Y0, 0 < virtualQuantile r y ∧
      r (virtualQuantile r y) / virtualQuantile r y ≤ P)
    (hlink : ∀ p ∈ Icc v P, 1 - p * (1 - sellQuantile r p) / (p * Real.exp (-D) +
      (p - 1) * (1 - sellQuantile r p) * (1 - Real.exp (-D))) ≤ sellQuantile rb p)
    (hslack : ∀ p ∈ Icc v P, R γ + Real.log (1 + p * (1 - (1 - sellQuantile r p)) /
      (1 - sellQuantile r p)) ≤ R p - δs) :
    ∀ y ∈ Ico 1 Y0,
      ∃ (p φ' Fp Fp' : ℝ),
        vs ≤ p ∧ p ≤ γ' ∧ y ≤ φ' ∧ φ' ≤ γ ∧ 0 < Fp ∧ Fp ≤ 1 ∧
        Fp' = p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))) ∧
        (γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x ∧
        (∀ x ∈ Ioo y φ', virtualCDF rb x ≤ Fp') ∧
        ∫ x in φ'..γ, virtualCDF rb x ≤ (γ - φ') - (p - φ') * (1 - Fp') ∧
        R γ + Real.log (1 + p * (1 - Fp) / Fp) ≤ R p - δs := by
  intro y hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hr0le : 0 ≤ r 0 := hr0.ge
  set q := sellQuantile r v with hqdef
  set qy := virtualQuantile r y with hqy
  have hqy0 : 0 < qy := (hY0 y hy).1
  -- `q_y ≤ q`: past the maximizer, right slopes are `≤ 0 < y`
  have hqyq : qy ≤ q := by
    refine csSup_le (insert_nonempty _ _) ?_
    rintro w' (rfl | ⟨hw', hle⟩)
    · exact hsv.1.le
    · by_contra hgt
      push Not at hgt
      have hs := rightSlope_le_slope_left hr hsv.1.le hgt hw'.2
      have : slope r q w' ≤ 0 := by
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hmax w' ⟨hw'.1.le, hw'.2.le⟩])
          (by linarith)
      linarith
  -- the price at `q_y`
  set p := r qy / qy with hp
  have hmaxy := fun x hx => sub_mul_le_virtualQuantile hr hc hy0 (x := x) hx
  have hpy : y ≤ p := by
    have := hmaxy 0 ⟨le_rfl, zero_le_one⟩
    rw [hr0] at this
    rw [hp, le_div_iff₀ hqy0]; linarith
  have hpv : v ≤ p := by
    have hmem : q ∈ sellSet r (r q / q) :=
      ⟨⟨hsv.1.le, hsv.2.le⟩, by rw [div_mul_cancel₀ _ hsv.1.ne']⟩
    have := (mem_sellSet_of_le hr hr0le hmem hqy0 hqyq).2
    rw [hrv, mul_div_assoc, div_self hsv.1.ne', mul_one] at this
    rw [hp, le_div_iff₀ hqy0]; linarith
  have hqy1 : qy ≤ 1 := virtualQuantile_le_one y
  have hpP : p ≤ P := (hY0 y hy).2
  -- the old sale probability at `p`
  have hsp_ge : qy ≤ sellQuantile r p :=
    le_csSup (bddAbove_sellSet p) ⟨⟨hqy0.le, hqy1⟩, by rw [hp, div_mul_cancel₀ _ hqy0.ne']⟩
  have hsp_lt : sellQuantile r p < 1 :=
    (sellQuantile_antitone (r := r) hr0le hpv).trans_lt hsv.2
  set Fp := 1 - sellQuantile r p with hFp
  refine ⟨p, y, Fp, p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))),
    hvs.trans hpv, hpP.trans hPγ', le_rfl, by linarith [hpy, hpP], by rw [hFp]; linarith,
    by rw [hFp]; linarith [hqy0, hsp_ge], rfl, ?_, fun x hx => absurd hx.2 (not_lt.2 hx.1.le), ?_,
    ?_⟩
  · -- old curve
    have h := integral_virtualCDF_ge hr hc hy0 (show y ≤ γ by linarith)
    rw [hr0, sub_zero] at h
    have e : r qy - y * qy = (p - y) * qy := by rw [hp]; field_simp
    have : (p - y) * qy ≤ (p - y) * (1 - Fp) := by
      rw [hFp, sub_sub_cancel]; exact mul_le_mul_of_nonneg_left hsp_ge (by linarith)
    linarith
  · -- new curve
    have hyγ : y ≤ γ := by linarith
    rw [integral_virtualCDF_eq_of_le hrb hcb hy0 hyγ htopb, hrb0, sub_zero]
    set sb := sellQuantile rb p
    have hsb := sellQuantile_mem hcb hrb0.ge p
    have hm := sub_mul_le_virtualQuantile hrb hcb hy0 hsb.1
    have hl := hlink p ⟨hpv, hpP⟩
    have : (p - y) * (1 - p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D)))) ≤
        (p - y) * sb := mul_le_mul_of_nonneg_left hl (by linarith)
    have : p * sb ≤ rb sb := hsb.2
    nlinarith
  · -- the (C2) slack at `p`
    have := hslack p ⟨hpv, hpP⟩
    rwa [← hFp] at this

/-- **Pointwise lower comparison witnesses for Lemma 21.2.** Let `r, rb` be concave and
continuous on `[0, 1]` with `r(0) = rb(0) = 0`, `r(x) ≤ Uo * x` on `[0, 1]`, `r` maximized at
`sellQuantile r v ∈ (0, 1)` with `r (sellQuantile r v) = v * sellQuantile r v`, `vs ≤ v`, `Uo ≤
γ' < γ`, and `rightSlope rb u ≤ γ` on `(0, 1)`. Write `s(p) = sellQuantile r p`, `H(p, F) = p *
F / (p * exp (-D) + (p - 1) * F * (1 - exp (-D)))`, and `Fp'(p) = H(p, 1 - s(p))`. Assume the
closed-interval link `1 - Fp'(p) ≤ sellQuantile rb p` and slack `R γ + log (1 + p * s(p) / (1 -
s(p))) ≤ R p - δs` on `[v, Uo]`. Then for every `y ∈ [1, topVirtual r)` there exist witnesses
`p, φ', Fp, Fp'` with `vs ≤ p ≤ γ'`, `y ≤ φ' ≤ γ`, `0 < Fp ≤ 1`, `Fp' = H(p, Fp)`, `(γ - y) - (p
- y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x`, `virtualCDF rb x ≤ Fp'` for `y < x < φ'`, `∫ x
in φ'..γ, virtualCDF rb x ≤ (γ - φ') - (p - φ') * (1 - Fp')`, and `R γ + log (1 + p * (1 - Fp) /
Fp) ≤ R p - δs`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.5 and Appendix I, Analysis
II (Lemma 21.2); this explicit four-witness construction with `φ' = y` and assumed `[v, Uo]`
link/slack is derived here. -/
theorem lemma21_lower_data {rb : ℝ → ℝ} {v Uo γ γ' D vs δs : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hcap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ Uo * x)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v))
    (hrv : r (sellQuantile r v) = v * sellQuantile r v)
    (hsv : sellQuantile r v ∈ Ioo (0 : ℝ) 1) (hvs : vs ≤ v)
    (hUoγ' : Uo ≤ γ') (hγ'γ : γ' < γ)
    (hrb : ConcaveOn ℝ (Icc 0 1) rb) (hcb : ContinuousOn rb (Icc 0 1)) (hrb0 : rb 0 = 0)
    (htopb : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope rb u ≤ γ)
    (hlink : ∀ p ∈ Icc v Uo, 1 - p * (1 - sellQuantile r p) / (p * Real.exp (-D) +
      (p - 1) * (1 - sellQuantile r p) * (1 - Real.exp (-D))) ≤ sellQuantile rb p)
    (hslack : ∀ p ∈ Icc v Uo, R γ + Real.log (1 + p * (1 - (1 - sellQuantile r p)) /
      (1 - sellQuantile r p)) ≤ R p - δs) :
    ∀ y ∈ Ico 1 (topVirtual r),
      ∃ (p φ' Fp Fp' : ℝ),
        vs ≤ p ∧ p ≤ γ' ∧ y ≤ φ' ∧ φ' ≤ γ ∧ 0 < Fp ∧ Fp ≤ 1 ∧
        Fp' = p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))) ∧
        (γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x ∧
        (∀ x ∈ Ioo y φ', virtualCDF rb x ≤ Fp') ∧
        ∫ x in φ'..γ, virtualCDF rb x ≤ (γ - φ') - (p - φ') * (1 - Fp') ∧
        R γ + Real.log (1 + p * (1 - Fp) / Fp) ≤ R p - δs := by
  refine lemma21_lower_data_gen hr hc hr0 hmax hrv hsv hvs hUoγ' hγ'γ hrb hcb hrb0 htopb
    (fun y hy => ?_) hlink hslack
  -- `q_y > 0`: some right slope exceeds `y`
  obtain ⟨_, ⟨w, hw, rfl⟩, hyw⟩ := exists_lt_of_lt_csSup
    (⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ : (rightSlope r '' Ioo 0 1).Nonempty) hy.2
  have hqy0 : 0 < virtualQuantile r y :=
    hw.1.trans_le (le_csSup (bddAbove_insert_virtualSet y) (mem_insert_of_mem _ ⟨hw, hyw.le⟩))
  -- the price at `q_y` is at most `Uo`
  refine ⟨hqy0, ?_⟩
  rw [div_le_iff₀ hqy0]
  linarith [hcap _ ⟨hqy0.le, virtualQuantile_le_one y⟩]

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
