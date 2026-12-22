/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.FactSixTwo
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma20

/-! # Removing units from the curve objective

For a finite family of revenue curves `rᵢ` put

* the bare price revenue `C(r, p) = p (1 - ∏ᵢ (1 - Pr[valueᵢ ≥ p]))` (`barePrice`), and
* the base objective `V(r) = ∑ᵢ rᵢ(0) + ∫_{x > 0} (1 - ∏ᵢ Dᵢ(x)) dx` (`baseObjective`), with
  `Dᵢ = virtualCDF rᵢ`.

Scaling every curve by `1/A` (`A > 0`) scales prices and virtual values by `1/A`:
`C(r/A, p) = C(r, A p)/A` (`barePrice_scale`, from the sale-set identity `sellSet_scale`) and
`V(r/A) = V(r)/A` (`baseObjective_scale`, from `virtualLaw_div_real_Iio` and the substitution
`x ↦ A x` on `(0, ∞)`).

Consequently (`objective_le_of_normalized`) a normalized bound `V(s) ≤ c*` for all valid families
with `C(s, p) ≤ 1` at `p > 1` gives `V(r) ≤ A c*` whenever `C(r, p) ≤ A` at every `p ≥ 0`, for every
real `A`: `A < 0` is impossible (`C(r, 0) = 0`), and `A = 0` follows from every positive bound.
The normalized bound itself is a hypothesis here.
-/

@[expose] public section

open Real Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw

/-- The bare price functional `p * (1 - ∏ i ∈ t, (1 - sellQuantile (rr i) p))` built from
`sellQuantile`; for valid revenue curves this is the expected anonymous posted-price revenue. -/
noncomputable def barePrice {ι : Type*} (t : Finset ι) (rr : ι → ℝ → ℝ) (p : ℝ) : ℝ :=
  p * (1 - ∏ i ∈ t, (1 - sellQuantile (rr i) p))

/-- The base objective `V(r) = ∑ᵢ rᵢ(0) + ∫_{x > 0} (1 - ∏ᵢ Dᵢ(x)) dx`. -/
noncomputable def baseObjective {ι : Type*} (t : Finset ι) (rr : ι → ℝ → ℝ) : ℝ :=
  ∑ i ∈ t, rr i 0 + ∫ x in Ioi (0 : ℝ), (1 - ∏ i ∈ t, virtualCDF (rr i) x)

/-- The curve `r / A`. -/
noncomputable def scaleCurve (A : ℝ) (r : ℝ → ℝ) : ℝ → ℝ := fun q => r q / A

/-- A valid curve: concave and continuous on `[0, 1]` with nonnegative endpoints. -/
def ValidCurve (r : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Icc 0 1) r ∧ ContinuousOn r (Icc 0 1) ∧ 0 ≤ r 0 ∧ 0 ≤ r 1

variable {A : ℝ}

/-- For `A > 0` and a valid revenue curve `r`, the rescaled curve `scaleCurve A r = (r · / A)`
is again a valid revenue curve. -/
theorem ValidCurve.scale {r : ℝ → ℝ} (hA : 0 < A) (h : ValidCurve r) :
    ValidCurve (scaleCurve A r) := by
  obtain ⟨hr, hc, h0, h1⟩ := h
  refine ⟨?_, hc.div_const A, div_nonneg h0 hA.le, div_nonneg h1 hA.le⟩
  refine (hr.smul (inv_nonneg.2 hA.le)).congr fun q _ => ?_
  simp [scaleCurve, div_eq_inv_mul]

/-- For `A > 0`, any curve `r`, and any price `p`, the sale set of `scaleCurve A r` at `p`
equals the sale set of `r` at `A * p`. -/
theorem sellSet_scale (hA : 0 < A) (r : ℝ → ℝ) (p : ℝ) :
    sellSet (scaleCurve A r) p = sellSet r (A * p) := by
  ext q
  change q ∈ Icc (0 : ℝ) 1 ∧ p * q ≤ r q / A ↔ q ∈ Icc (0 : ℝ) 1 ∧ A * p * q ≤ r q
  rw [le_div_iff₀ hA]
  have e : A * p * q = p * q * A := by ring
  rw [e]

/-- For `A > 0`, any curve `r` and any price `p`, `sellQuantile (scaleCurve A r) p =
sellQuantile r (A * p)`. -/
theorem sellQuantile_scale (hA : 0 < A) (r : ℝ → ℝ) (p : ℝ) :
    sellQuantile (scaleCurve A r) p = sellQuantile r (A * p) := by
  unfold sellQuantile
  rw [sellSet_scale hA]

/-- For `A > 0`, `r` concave on `[0, 1]` and any `x`, `virtualCDF (scaleCurve A r) x =
virtualCDF r (A * x)`. -/
theorem virtualCDF_scale (hA : 0 < A) {r : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (x : ℝ) :
    virtualCDF (scaleCurve A r) x = virtualCDF r (A * x) :=
  virtualLaw_div_real_Iio hA hr x

/-- For `A > 0`, any family `rr`, and any price `p`, `barePrice t (fun i => scaleCurve A (rr i))
p = barePrice t rr (A * p) / A`. -/
theorem barePrice_scale {ι : Type*} (t : Finset ι) (rr : ι → ℝ → ℝ) (hA : 0 < A) (p : ℝ) :
    barePrice t (fun i => scaleCurve A (rr i)) p = barePrice t rr (A * p) / A := by
  unfold barePrice
  simp only [sellQuantile_scale hA]
  rw [eq_div_iff hA.ne']
  ring

/-- For `A > 0` and curves `rr i` concave on `[0, 1]` for all `i ∈ t`, `baseObjective t (fun i
=> scaleCurve A (rr i)) = baseObjective t rr / A`. -/
theorem baseObjective_scale {ι : Type*} (t : Finset ι) {rr : ι → ℝ → ℝ} (hA : 0 < A)
    (hr : ∀ i ∈ t, ConcaveOn ℝ (Icc 0 1) (rr i)) :
    baseObjective t (fun i => scaleCurve A (rr i)) = baseObjective t rr / A := by
  have h1 : (fun x => 1 - ∏ i ∈ t, virtualCDF (scaleCurve A (rr i)) x) =
      fun x => 1 - ∏ i ∈ t, virtualCDF (rr i) (A * x) := by
    funext x
    rw [Finset.prod_congr rfl fun i hi => virtualCDF_scale hA (hr i hi) x]
  have hsub := integral_comp_mul_left_Ioi (fun y => 1 - ∏ i ∈ t, virtualCDF (rr i) y) 0 hA
  simp only [mul_zero, smul_eq_mul] at hsub
  have hint : ∫ x in Ioi (0 : ℝ), (1 - ∏ i ∈ t, virtualCDF (scaleCurve A (rr i)) x) =
      A⁻¹ * ∫ x in Ioi (0 : ℝ), (1 - ∏ i ∈ t, virtualCDF (rr i) x) := by
    rw [h1]
    exact hsub
  have hsum : ∑ i ∈ t, scaleCurve A (rr i) 0 = (∑ i ∈ t, rr i 0) / A := by
    rw [Finset.sum_div]
    rfl
  change ∑ i ∈ t, scaleCurve A (rr i) 0 +
      ∫ x in Ioi (0 : ℝ), (1 - ∏ i ∈ t, virtualCDF (scaleCurve A (rr i)) x) =
    (∑ i ∈ t, rr i 0 + ∫ x in Ioi (0 : ℝ), (1 - ∏ i ∈ t, virtualCDF (rr i) x)) / A
  rw [hint, hsum]
  ring

/-- At price `0` the bare price revenue is `0`, so a bound `C(r, p) ≤ A` on `p ≥ 0` forces
`A ≥ 0`. -/
theorem nonneg_of_barePrice_le {ι : Type*} (t : Finset ι) (rr : ι → ℝ → ℝ)
    (hC : ∀ p, 0 ≤ p → barePrice t rr p ≤ A) : 0 ≤ A := by
  have h := hC 0 le_rfl
  rw [barePrice, zero_mul] at h
  exact h

/-- **Removing units.** Suppose every family of valid curves (`ValidCurve`) with `barePrice ≤ 1`
on `(1, ∞)` has `baseObjective ≤ cStar`. Then for any family of valid curves `rr` and any real
`A` with `barePrice t rr p ≤ A` for all `p ≥ 0` (which forces `A ≥ 0`), `baseObjective t rr ≤ A
* cStar`. -/
theorem objective_le_of_normalized {ι : Type*} (t : Finset ι) {cStar : ℝ}
    (hnorm : ∀ ss : ι → ℝ → ℝ, (∀ i ∈ t, ValidCurve (ss i)) →
      (∀ p, 1 < p → barePrice t ss p ≤ 1) → baseObjective t ss ≤ cStar)
    {rr : ι → ℝ → ℝ} (hr : ∀ i ∈ t, ValidCurve (rr i))
    (hC : ∀ p, 0 ≤ p → barePrice t rr p ≤ A) : baseObjective t rr ≤ A * cStar := by
  have hpos : ∀ B : ℝ, 0 < B → (∀ p, 0 ≤ p → barePrice t rr p ≤ B) →
      baseObjective t rr ≤ B * cStar := by
    intro B hB hCB
    have hs := hnorm (fun i => scaleCurve B (rr i)) (fun i hi => (hr i hi).scale hB)
      (fun p hp => by
        rw [barePrice_scale t rr hB, div_le_one hB]
        exact hCB (B * p) (mul_pos hB (by linarith)).le)
    rw [baseObjective_scale t hB fun i hi => (hr i hi).1, div_le_iff₀ hB] at hs
    linarith
  rcases eq_or_lt_of_le (nonneg_of_barePrice_le t rr hC) with h0 | hA
  · rw [← h0, zero_mul]
    have hε : ∀ ε : ℝ, 0 < ε → baseObjective t rr ≤ ε * cStar := fun ε hε =>
      hpos ε hε fun p hp => (hC p hp).trans (by rw [← h0]; exact hε.le)
    by_cases hc : cStar ≤ 0
    · have := hε 1 one_pos
      linarith
    · have hc' : 0 < cStar := lt_of_not_ge hc
      by_contra hV
      have hV' : 0 < baseObjective t rr := lt_of_not_ge hV
      have h := hε (baseObjective t rr / (2 * cStar)) (div_pos hV' (mul_pos two_pos hc'))
      have key : baseObjective t rr / (2 * cStar) * cStar = baseObjective t rr / 2 := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (mul_pos two_pos hc').ne' two_ne_zero]
        ring
      rw [key] at h
      linarith
  · exact hpos A hA hC

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
