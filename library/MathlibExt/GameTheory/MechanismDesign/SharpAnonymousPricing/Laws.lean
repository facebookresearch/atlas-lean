/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Statement
public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.RawRegular
public import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw

@[expose] public section

/-! # The special laws of JQ: `Tri(∞)` and triangular laws

* `triInf` is `Tri(∞)` of JQ §2.5, built as the image of `unitUniform` on `[0, 1)` under
  `triInfQuantile`: `F(p) = p / (p + 1)` for `p ≥ 0`, extended revenue curve `r(q) = 1 - q`.
  It has unbounded support; `r(0) = 1` is a limit, attained by no finite price.
* `triLaw v q` (`v > 0`, `0 < q < 1`) reuses the canonical triangular law
  `SingleItemPricing.triLaw` at top value `v` and scale `r = v * q / (1 - q)` (atom mass `q` at
  `v`), transporting CDF, acceptance, and extended revenue-curve results to the sharp interface. -/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- The uniform law on `[0, 1)`. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure unitUniform :=
  ⟨by simp [unitUniform, Real.volume_Ico]⟩

/-- If `{u ∈ [0,1) : g u < p} = [0, c)` then the image law gives `Pr[x < p] = c`. -/
lemma map_unitUniform_real_Iio {g : ℝ → ℝ} (hg : Measurable g) {p c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hset : ∀ u ∈ Ico (0 : ℝ) 1, g u < p ↔ u < c) :
    (unitUniform.map g).real (Iio p) = c := by
  rw [measureReal_def, Measure.map_apply hg measurableSet_Iio, unitUniform,
    Measure.restrict_apply (hg measurableSet_Iio)]
  have : g ⁻¹' Iio p ∩ Ico 0 1 = Ico 0 c := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ico]
    constructor
    · rintro ⟨h, h0, h1⟩
      exact ⟨h0, (hset u ⟨h0, h1⟩).mp h⟩
    · rintro ⟨h0, h⟩
      have h1 : u < 1 := lt_of_lt_of_le h hc1
      exact ⟨(hset u ⟨h0, h1⟩).mpr h, h0, h1⟩
  rw [this, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hc0]

/-! ## `Tri(∞)` -/

/-- Quantile function of `Tri(∞)`: `u ↦ u / (1 - u)`. -/
noncomputable def triInfQuantile (u : ℝ) : ℝ := u / (1 - u)

lemma measurable_triInfQuantile : Measurable triInfQuantile :=
  measurable_id.div (measurable_const.sub measurable_id)

/-- `Tri(∞)` is the image of `unitUniform` under `triInfQuantile`; its left CDF at `p ≥ 0` is
`p / (p + 1)`. -/
noncomputable def triInf : Measure ℝ := unitUniform.map triInfQuantile

instance : IsProbabilityMeasure triInf := by unfold triInf; infer_instance

/-- `Pr_{Tri(∞)}[x < p] = p / (p + 1)` for `p ≥ 0`. -/
theorem triInf_leftCDF {p : ℝ} (hp : 0 ≤ p) : leftCDF triInf p = p / (p + 1) := by
  unfold leftCDF triInf
  refine map_unitUniform_real_Iio measurable_triInfQuantile (by positivity)
    ((div_le_one (by linarith)).mpr (by linarith)) (fun u hu => ?_)
  have h1 : 0 < 1 - u := by linarith [hu.2]
  unfold triInfQuantile
  rw [div_lt_iff₀ h1, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- For `p ≥ 0`, the shifted equal-revenue law `triInf` satisfies `triInf.real (Ici p) = 1 / (p
+ 1)`. -/
lemma triInf_real_Ici {p : ℝ} (hp : 0 ≤ p) : triInf.real (Ici p) = 1 / (p + 1) := by
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have := triInf_leftCDF hp
  unfold leftCDF at this
  rw [this]; field_simp; ring

/-- The law `triInf` puts zero measure on `(-∞, 0)`. -/
lemma triInf_nonneg : triInf (Iio 0) = 0 := by
  have h := triInf_leftCDF (le_refl (0 : ℝ))
  unfold leftCDF at h
  rw [measureReal_def] at h
  simp only [zero_add, div_one] at h
  exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)

/-- The law `triInf` is a valid nonnegative probability value law (`IsValueLaw triInf`). -/
theorem isValueLaw_triInf : IsValueLaw triInf := ⟨inferInstance, triInf_nonneg⟩

/-- The quantile price of `Tri(∞)` at `q ∈ (0, 1]` is `(1 - q) / q`. -/
lemma triInf_quantilePrice {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice triInf q = (1 - q) / q := by
  unfold quantilePrice
  have hset : {p : ℝ | 0 ≤ p ∧ leftCDF triInf p ≤ 1 - q} = Icc 0 ((1 - q) / q) := by
    ext p
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hp, h⟩
      rw [triInf_leftCDF hp, div_le_iff₀ (by linarith)] at h
      refine ⟨hp, (le_div_iff₀ hq0).mpr (by nlinarith)⟩
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      rw [triInf_leftCDF hp, div_le_iff₀ (by linarith)]
      rw [le_div_iff₀ hq0] at h
      nlinarith
  rw [hset, csSup_Icc (div_nonneg (by linarith) hq0.le)]

/-- As `p → ∞`, posted-price revenue `p * (1 - leftCDF triInf p)` under `triInf` tends to `1`. -/
lemma triInf_tendsto : Tendsto (fun p => p * (1 - leftCDF triInf p)) atTop (𝓝 1) := by
  have heq : (fun p : ℝ => p * (1 - leftCDF triInf p)) =ᶠ[atTop] fun p => 1 - 1 / (p + 1) := by
    filter_upwards [eventually_ge_atTop 0] with p hp
    rw [triInf_leftCDF hp]; field_simp; ring
  rw [tendsto_congr' heq]
  have : Tendsto (fun p : ℝ => 1 / (p + 1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_atTop_add_const_right atTop 1 tendsto_id).inv_tendsto_atTop
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this

/-- The revenue curve of `Tri(∞)` is `r(q) = 1 - q` on `[0, 1]`. -/
theorem triInf_revenueCurve {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : revenueCurve triInf q = 1 - q := by
  unfold revenueCurve
  by_cases h0 : q = 0
  · subst h0; simp [triInf_tendsto.limUnder_eq]
  · simp only [h0, ↓reduceIte]
    rw [triInf_quantilePrice (lt_of_le_of_ne hq.1 (Ne.symm h0)) hq.2]
    field_simp

/-- `Tri(∞)` is regular. -/
theorem isRegular_triInf : IsRegular triInf := by
  refine ⟨isValueLaw_triInf, ?_, ?_, ?_⟩
  · rw [triInf_revenueCurve ⟨le_refl 0, zero_le_one⟩, sub_zero]; exact triInf_tendsto
  · exact ((continuous_const.sub continuous_id).continuousOn).congr
      (fun q hq => triInf_revenueCurve hq)
  · refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy : a • x + b • y ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
    rw [triInf_revenueCurve hx, triInf_revenueCurve hy, triInf_revenueCurve hxy]
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; nlinarith

/-! ## Triangular laws `Tri(v, q)` via `SingleItemPricing.triLaw` -/

/-- Parameter conversion to `SingleItemPricing.TriParam`: for top value `v > 0` and top-atom mass
`q ∈ (0, 1)`, the canonical continuous-part scale is `r = v * q / (1 - q)`. -/
noncomputable def triParam (v q : ℝ) (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    SingleItemPricing.TriParam :=
  ⟨v, v * q / (1 - q), hv, div_pos (mul_pos hv hq0) (sub_pos.mpr hq1)⟩

/-- The triangular law `Tri(v, q)`: for `v > 0` and `0 < q < 1`, this is the canonical measure
`SingleItemPricing.triLaw (triParam v q hv hq0 hq1)` with top value `v` and scale
`r = v * q / (1 - q)` (atom mass `q` at `v`); outside that domain it defaults to
`Measure.dirac v`. -/
noncomputable def triLaw (v q : ℝ) : Measure ℝ :=
  if h : 0 < v ∧ 0 < q ∧ q < 1 then
    SingleItemPricing.triLaw (triParam v q h.1 h.2.1 h.2.2)
  else Measure.dirac v

instance (v q : ℝ) : IsProbabilityMeasure (triLaw v q) := by
  unfold triLaw; split_ifs <;> infer_instance

/-- On valid parameters `v > 0`, `0 < q < 1`, `triLaw v q` equals the canonical
`SingleItemPricing.triLaw` with `θ.v = v` and `θ.r = v * q / (1 - q)`. -/
theorem triLaw_eq_canonical {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    triLaw v q = SingleItemPricing.triLaw (triParam v q hv hq0 hq1) := by
  unfold triLaw
  exact dite_eq_left ⟨hv, hq0, hq1⟩

/-- For `v > 0`, `0 < q < 1` and `0 ≤ p ≤ v`, the strict CDF of `Tri(v, q)` at `p` is
`p * (1 - q) / (p * (1 - q) + v * q)`. -/
theorem triLaw_leftCDF {v q p : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p)
    (hpv : p ≤ v) : leftCDF (triLaw v q) p = p * (1 - q) / (p * (1 - q) + v * q) := by
  rw [triLaw_eq_canonical hv hq0 hq1, leftCDF, measureReal_def, SingleItemPricing.triLaw_Iio]
  have hnv : ¬ v < p := not_lt.mpr hpv
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hr : 0 < v * q / (1 - q) := div_pos (mul_pos hv hq0) h1q
  simp only [triParam, hnv, ↓reduceIte, SingleItemPricing.triG, max_eq_left hp0]
  rw [ENNReal.toReal_ofReal (div_nonneg hp0 (by linarith))]
  have hden : p * (1 - q) + v * q ≠ 0 := by nlinarith [mul_pos hv hq0]
  field_simp [h1q.ne', hden]

/-- `Pr_{Tri(v,q)}[x < p] = 1` for `v > 0`, `0 < q < 1`, and `p > v`. -/
theorem triLaw_leftCDF_of_lt {v q p : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) (hvp : v < p) :
    leftCDF (triLaw v q) p = 1 := by
  rw [triLaw_eq_canonical hv hq0 hq1, leftCDF, measureReal_def, SingleItemPricing.triLaw_Iio]
  simp [triParam, hvp]

/-- `Pr_{Tri(v,q)}[x < v] = 1 - q` for `v > 0` and `0 < q < 1`. -/
lemma triLaw_leftCDF_self {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    leftCDF (triLaw v q) v = 1 - q := by
  rw [triLaw_leftCDF hv hq0 hq1 hv.le le_rfl]
  have : v * (1 - q) + v * q = v := by ring
  rw [this]; field_simp

/-- `Pr_{Tri(v,q)}[x ≥ v] = q` for `v > 0` and `0 < q < 1`: the atom at `v`. -/
lemma triLaw_real_Ici_self {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    (triLaw v q).real (Ici v) = q := by
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have := triLaw_leftCDF_self hv hq0 hq1
  unfold leftCDF at this
  rw [this]; ring

/-- For `v > 0` and `q ∈ (0, 1)`, `triLaw v q` puts zero measure on `(-∞, 0)`. -/
lemma triLaw_nonneg {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    triLaw v q (Iio 0) = 0 := by
  rw [triLaw_eq_canonical hv hq0 hq1]
  exact SingleItemPricing.triLaw_Iio_zero _

/-- For `v > 0` and `q ∈ (0, 1)`, `triLaw v q` is a valid value law (`IsValueLaw`). -/
theorem isValueLaw_triLaw {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    IsValueLaw (triLaw v q) := ⟨inferInstance, triLaw_nonneg hv hq0 hq1⟩

/-- For `v > 0` and `q ∈ (0, 1)`, posted-price revenue under `triLaw v q` tends to `0` as
`p → ∞`. -/
lemma triLaw_tendsto {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun p => p * (1 - leftCDF (triLaw v q) p)) atTop (𝓝 0) := by
  have heq : (fun p : ℝ => p * (1 - leftCDF (triLaw v q) p)) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_gt_atTop v] with p hp
    rw [triLaw_leftCDF_of_lt hv hq0 hq1 hp]; ring
  rw [tendsto_congr' heq]; exact tendsto_const_nhds

/-- For `v > 0` and `0 < q < 1`, `Tri(v, q)` is extended-regular (`IsRegular`), by
`SingleItemPricing.isRegular_triLaw` and `extended_regular_of_raw`. -/
theorem isRegular_triLaw {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    IsRegular (triLaw v q) := by
  rw [triLaw_eq_canonical hv hq0 hq1]
  exact extended_regular_of_raw (SingleItemPricing.triLaw_Iio_zero _)
    (SingleItemPricing.isRegular_triLaw _)

/-- For `v > 0`, `0 < q < 1` and `0 ≤ x ≤ 1`, the extended revenue curve of `Tri(v, q)` at `x` is
`min (v * x) (v * q * (1 - x) / (1 - q))`. At positive quantiles this follows from
`SingleItemPricing.revenueCurve_triLaw`; at zero it follows from the high-price limit. -/
theorem triLaw_revenueCurve {v q x : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    revenueCurve (triLaw v q) x = min (v * x) (v * q * (1 - x) / (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  by_cases h0 : x = 0
  · subst h0
    rw [revenueCurve, ite_eq_left rfl, (triLaw_tendsto hv hq0 hq1).limUnder_eq, mul_zero, sub_zero]
    exact (min_eq_left (div_nonneg (by nlinarith) h1q.le)).symm
  · have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
    rw [← raw_revenueCurve_eq (isRegular_triLaw hv hq0 hq1) ⟨hx0, hx.2⟩,
      triLaw_eq_canonical hv hq0 hq1, SingleItemPricing.revenueCurve_triLaw _ hx0 hx.2]
    simp only [triParam]
    congr 1; ring

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
