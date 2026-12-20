/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Modified Kelvin equation for cylindrical pores

Equation (7) estimates the equilibrium condensation pressure using the prescribed meniscus
curvature `2 / (rₚ - t_c)`. The formulas are defined for all real inputs. Their physical regime
has `0 < γ`, `0 < Vₘ`, `0 < R`, `0 < T`, and a film of thickness `0 ≤ t_c < rₚ`. Converting a
relative pressure to an absolute pressure also assumes a positive saturation pressure `0 < p₀`.

The pressure bounds, comparisons, and recovery of the radius need only `0 < rₚ - t_c` of the
geometric assumptions, not `0 ≤ t_c`. The film thickness is an input here; if it comes from a
pressure-dependent thickness curve, the equation is implicit in the pressure.

## Reference

M. Thommes et al., *Physisorption of gases, with special reference to the evaluation of surface
area and pore size distribution (IUPAC Technical Report)*, Pure Appl. Chem. **87** (2015),
1051–1069, §7.2, Eqn (7). <https://doi.org/10.1515/pac-2014-1117>
-/

@[expose] public section

namespace Domains.Chemistry.Physisorption.ModifiedKelvinEquation

open Filter Topology

/-- For arbitrary real inputs, the model log-relative pressure is `-(2γVₘ) / (RT(rₚ - t_c))`. -/
noncomputable def kelvinLogRelPressure (γ Vₘ R T rₚ t_c : ℝ) : ℝ :=
  -(2 * γ * Vₘ) / (R * T * (rₚ - t_c))

/-- For arbitrary real inputs, the model relative pressure is the exponential of
`kelvinLogRelPressure γ Vₘ R T rₚ t_c`. -/
noncomputable def kelvinRelPressure (γ Vₘ R T rₚ t_c : ℝ) : ℝ :=
  Real.exp (kelvinLogRelPressure γ Vₘ R T rₚ t_c)

/-- For arbitrary real inputs, the model pressure is `p₀` times the model relative pressure. -/
noncomputable def kelvinPressure (γ Vₘ R T p₀ rₚ t_c : ℝ) : ℝ :=
  p₀ * kelvinRelPressure γ Vₘ R T rₚ t_c

/-- For all real inputs, the effective-radius formula is `-(2γVₘ) / (RT log(relP))`. If
`0 < γ`, `0 < Vₘ`, `0 < R`, `0 < T`, and `0 < relP < 1`, it gives a positive effective radius.
For a physical film with `0 ≤ t_c < rₚ`, applying it to the model ratio recovers `rₚ - t_c`,
not the bare radius `rₚ`. Converting the ratio to absolute pressure uses `0 < p₀`. -/
noncomputable def kelvinEffectiveRadius (γ Vₘ R T relP : ℝ) : ℝ :=
  -(2 * γ * Vₘ) / (R * T * Real.log relP)

/-- If `0 < p₀` and `0 < p`, then `log (p / p₀) = -(2γVₘ) / (RT(rₚ - t_c))` if and only if
`p = kelvinPressure γ Vₘ R T p₀ rₚ t_c`. No sign assumptions on the other inputs are needed. -/
theorem log_div_eq_iff_eq_kelvinPressure {γ Vₘ R T p₀ p rₚ t_c : ℝ} (hp₀ : 0 < p₀)
    (hp : 0 < p) : Real.log (p / p₀) = -(2 * γ * Vₘ) / (R * T * (rₚ - t_c)) ↔
      p = kelvinPressure γ Vₘ R T p₀ rₚ t_c := by
  rw [← Real.exp_eq_exp, Real.exp_log (div_pos hp hp₀), div_eq_iff hp₀.ne', mul_comm]
  rfl

/-- If `0 < γ`, `0 < Vₘ`, `0 < R`, `0 < T`, and `t_c < rₚ`, then the model log-relative
pressure is strictly negative. -/
theorem kelvinLogRelPressure_neg {γ Vₘ R T rₚ t_c : ℝ} (hγ : 0 < γ) (hV : 0 < Vₘ)
    (hR : 0 < R) (hT : 0 < T) (hr : t_c < rₚ) : kelvinLogRelPressure γ Vₘ R T rₚ t_c < 0 :=
  div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (mul_pos zero_lt_two hγ) hV))
    (mul_pos (mul_pos hR hT) (sub_pos.mpr hr))

/-- If `0 < γ`, `0 < Vₘ`, `0 < R`, `0 < T`, and `t_c < rₚ`, the model relative pressure
belongs to the open interval `(0, 1)`. -/
theorem kelvinRelPressure_mem_Ioo {γ Vₘ R T rₚ t_c : ℝ} (hγ : 0 < γ) (hV : 0 < Vₘ)
    (hR : 0 < R) (hT : 0 < T) (hr : t_c < rₚ) : kelvinRelPressure γ Vₘ R T rₚ t_c ∈
      Set.Ioo 0 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (kelvinLogRelPressure_neg hγ hV hR hT hr)⟩

/-- If `0 < γ`, `0 < Vₘ`, `0 < R`, `0 < T`, `0 < p₀`, and `t_c < rₚ`, then the model
pressure belongs to the open interval `(0, p₀)`. -/
theorem kelvinPressure_mem_Ioo {γ Vₘ R T p₀ rₚ t_c : ℝ} (hγ : 0 < γ) (hV : 0 < Vₘ)
    (hR : 0 < R) (hT : 0 < T) (hp₀ : 0 < p₀) (hr : t_c < rₚ) :
    kelvinPressure γ Vₘ R T p₀ rₚ t_c ∈ Set.Ioo 0 p₀ := by
  obtain ⟨hpos, hlt⟩ := kelvinRelPressure_mem_Ioo hγ hV hR hT hr
  exact ⟨mul_pos hp₀ hpos, mul_lt_of_lt_one_right hp₀ hlt⟩

/-- If `0 < γ`, `0 < Vₘ`, `0 < R`, `0 < T`, and `0 < r₁ - t₁ < r₂ - t₂`, then the model
relative pressure at `(r₁, t₁)` is strictly less than at `(r₂, t₂)`. -/
theorem kelvinRelPressure_lt_of_effectiveRadius_lt {γ Vₘ R T r₁ t₁ r₂ t₂ : ℝ}
    (hγ : 0 < γ) (hV : 0 < Vₘ) (hR : 0 < R) (hT : 0 < T) (h₁ : 0 < r₁ - t₁)
    (h₁₂ : r₁ - t₁ < r₂ - t₂) : kelvinRelPressure γ Vₘ R T r₁ t₁ <
      kelvinRelPressure γ Vₘ R T r₂ t₂ := by
  unfold kelvinRelPressure kelvinLogRelPressure
  rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left (mul_pos (mul_pos zero_lt_two hγ) hV)
    (mul_pos (mul_pos hR hT) h₁) (mul_lt_mul_of_pos_left h₁₂ (mul_pos hR hT))

/-- If `0 < γ`, `0 < Vₘ`, `0 < R`, and `0 < T`, the pressure ratio at `(rₚ, t_c) = (4, 3)`
is strictly lower than at `(3, 1)`: the wall radius grows by one but the film grows by two. -/
theorem kelvinRelPressure_four_three_lt_three_one {γ Vₘ R T : ℝ} (hγ : 0 < γ) (hV : 0 < Vₘ)
    (hR : 0 < R) (hT : 0 < T) :
    kelvinRelPressure γ Vₘ R T 4 3 < kelvinRelPressure γ Vₘ R T 3 1 :=
  kelvinRelPressure_lt_of_effectiveRadius_lt hγ hV hR hT (by norm_num) (by norm_num)

/-- If `0 < γ`, `0 < Vₘ`, `0 < R`, `0 < T`, and `t_c < rₚ`, applying the effective-radius
formula to the model relative pressure gives `rₚ - t_c`. -/
theorem kelvinEffectiveRadius_kelvinRelPressure {γ Vₘ R T rₚ t_c : ℝ} (hγ : 0 < γ)
    (hV : 0 < Vₘ) (hR : 0 < R) (hT : 0 < T) (hr : t_c < rₚ) :
    kelvinEffectiveRadius γ Vₘ R T (kelvinRelPressure γ Vₘ R T rₚ t_c) = rₚ - t_c := by
  have hneg := kelvinLogRelPressure_neg hγ hV hR hT hr
  unfold kelvinLogRelPressure at hneg
  rw [← div_div] at hneg
  unfold kelvinEffectiveRadius kelvinRelPressure kelvinLogRelPressure
  simp only [Real.log_exp, ← div_div _ (R * T)]
  exact div_div_cancel₀ (div_ne_zero_iff.mp hneg.ne).1

/-- If `0 < γ`, `0 < Vₘ`, `0 < R`, `0 < T`, and `t_c < rₚ`, the pore radius `rₚ` equals
`t_c` plus the effective radius recovered from the model relative pressure. -/
theorem poreRadius_eq_film_add_kelvinEffectiveRadius {γ Vₘ R T rₚ t_c : ℝ} (hγ : 0 < γ)
    (hV : 0 < Vₘ) (hR : 0 < R) (hT : 0 < T) (hr : t_c < rₚ) :
    rₚ = t_c + kelvinEffectiveRadius γ Vₘ R T (kelvinRelPressure γ Vₘ R T rₚ t_c) := by
  rw [kelvinEffectiveRadius_kelvinRelPressure hγ hV hR hT hr, add_sub_cancel]

/-- If `0 < γ`, `0 < Vₘ`, `0 < R`, `0 < T`, and `relP ∈ (0, 1)`, the effective radius
recovered from `relP` is strictly positive. -/
theorem kelvinEffectiveRadius_pos {γ Vₘ R T relP : ℝ} (hγ : 0 < γ) (hV : 0 < Vₘ)
    (hR : 0 < R) (hT : 0 < T) (hp : relP ∈ Set.Ioo 0 1) :
    0 < kelvinEffectiveRadius γ Vₘ R T relP :=
  div_pos_of_neg_of_neg (neg_lt_zero.mpr (mul_pos (mul_pos zero_lt_two hγ) hV))
    (mul_neg_of_pos_of_neg (mul_pos hR hT) (Real.log_neg hp.1 hp.2))

/-- If `0 < γ`, `0 < Vₘ`, `0 < R`, `0 < T`, and `relP ∈ (0, 1)`, then for any film
thickness `t_c`, the model at pore radius `t_c + kelvinEffectiveRadius γ Vₘ R T relP`
returns exactly `relP`. -/
theorem kelvinRelPressure_add_kelvinEffectiveRadius {γ Vₘ R T relP : ℝ} (t_c : ℝ)
    (hγ : 0 < γ) (hV : 0 < Vₘ) (hR : 0 < R) (hT : 0 < T) (hp : relP ∈ Set.Ioo 0 1) :
    kelvinRelPressure γ Vₘ R T (t_c + kelvinEffectiveRadius γ Vₘ R T relP) t_c = relP := by
  have hc : -(2 * γ * Vₘ) / (R * T) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (mul_pos (mul_pos zero_lt_two hγ) hV).ne') (mul_pos hR hT).ne'
  unfold kelvinRelPressure kelvinLogRelPressure kelvinEffectiveRadius
  simp only [add_sub_cancel_left, ← div_div _ (R * T), div_div_cancel₀ hc, Real.exp_log hp.1]

/-- For any fixed real `γ`, `Vₘ`, `R`, `T`, and `t_c`, set `rₚ = t_c + x`. As the effective
radius `x` tends to `+∞`, the model relative pressure tends to `1`. -/
theorem tendsto_kelvinRelPressure_atTop (γ Vₘ R T t_c : ℝ) :
    Tendsto (fun x ↦ kelvinRelPressure γ Vₘ R T (t_c + x) t_c) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ ↦ -(2 * γ * Vₘ) / (R * T) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [kelvinRelPressure, kelvinLogRelPressure, add_sub_cancel_left, Function.comp_def,
    Real.exp_zero, div_div] using (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp h

/-- If `0 < γ`, `0 < Vₘ`, `0 < R`, and `0 < T`, then for any fixed `t_c` and `rₚ = t_c + x`,
the model relative pressure tends to `0` as the effective radius `x` tends to `0` from above. -/
theorem tendsto_kelvinRelPressure_nhdsGT_zero {γ Vₘ R T : ℝ} (t_c : ℝ) (hγ : 0 < γ)
    (hV : 0 < Vₘ) (hR : 0 < R) (hT : 0 < T) :
    Tendsto (fun x ↦ kelvinRelPressure γ Vₘ R T (t_c + x) t_c) (𝓝[>] 0) (𝓝 0) := by
  have hc : -(2 * γ * Vₘ) / (R * T) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (mul_pos zero_lt_two hγ) hV)) (mul_pos hR hT)
  have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop_of_neg hc
  simpa only [kelvinRelPressure, kelvinLogRelPressure, add_sub_cancel_left, Function.comp_def,
    ← div_eq_mul_inv, div_div] using Real.tendsto_exp_atBot.comp h

/-- If `0 < γ`, `0 < Vₘ`, `0 < R`, and `0 < rₚ - t_c`, the model relative pressure is
strictly increasing as a function of temperature on `0 < T`. -/
theorem kelvinRelPressure_strictMonoOn_temperature {γ Vₘ R rₚ t_c : ℝ} (hγ : 0 < γ)
    (hV : 0 < Vₘ) (hR : 0 < R) (hr : 0 < rₚ - t_c) :
    StrictMonoOn (fun T ↦ kelvinRelPressure γ Vₘ R T rₚ t_c) (Set.Ioi 0) := by
  intro T₁ h₁ T₂ _ h₁₂
  unfold kelvinRelPressure kelvinLogRelPressure
  rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left (mul_pos (mul_pos zero_lt_two hγ) hV)
    (mul_pos (mul_pos hR h₁) hr) (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₁₂ hR) hr)

/-- If `0 < Vₘ`, `0 < R`, `0 < T`, and `0 < rₚ - t_c`, the model relative pressure is
strictly decreasing as a function of surface tension on `0 < γ`. -/
theorem kelvinRelPressure_strictAntiOn_surfaceTension {Vₘ R T rₚ t_c : ℝ} (hV : 0 < Vₘ)
    (hR : 0 < R) (hT : 0 < T) (hr : 0 < rₚ - t_c) :
    StrictAntiOn (fun γ ↦ kelvinRelPressure γ Vₘ R T rₚ t_c) (Set.Ioi 0) := by
  intro γ₁ _ γ₂ _ h₁₂
  unfold kelvinRelPressure kelvinLogRelPressure
  rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₁₂ zero_lt_two) hV)
    (mul_pos (mul_pos hR hT) hr)

end Domains.Chemistry.Physisorption.ModifiedKelvinEquation
