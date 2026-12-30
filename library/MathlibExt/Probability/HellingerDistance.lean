/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import MathlibExt.InformationTheory.MeasurePinsker

/-!
# The Hellinger distance between measures

For finite measures `μ` and `ν` on the same space (in practice probability measures), the
Hellinger distance is

`d_Hell(μ, ν) = (½ ∫ (√(dμ/dζ) - √(dν/dζ))² dζ)^{1/2}`,

where `ζ` is a measure dominating both. Here `ζ = μ + ν`, which makes the definition free of
choices. The normalising constant `½` is the one of Dashti and Stuart, *The Bayesian Approach to
Inverse Problems* (arXiv:1302.6989v4, 2015), Section 7.2.4, Definition 7.11; with it the distance
between probability measures lies in `[0, 1]` (their remark after (7.21)). The definition below
accepts any measures, but it is meaningful only for finite ones: for infinite measures the integral
can diverge, and Mathlib's convention that a non-integrable function has integral `0` then gives a
meaningless value (Lebesgue measure and twice Lebesgue measure on `ℝ` are at "distance" `0`).

## Main results

* `hellingerDist`: the definition, with reference measure `μ + ν`.
* `hellingerDist_withDensity`: if `μ = ρ.withDensity f` and `ν = ρ.withDensity g` for a
  σ-finite `ρ` and almost everywhere finite measurable densities, then
  `d_Hell(μ, ν)² = ½ ∫ (√f - √g)² dρ`. So any common dominating measure gives the same value,
  which is the form used by Dashti and Stuart (their Definition 7.11 with reference measure `ρ`,
  and (7.21) when `ρ = μ`).
* `hellingerDist_nonneg`, `hellingerDist_comm`, `hellingerDist_self`.
* `hellingerDist_le_sqrt_totalVariationDist`: for probability measures,
  `d_Hell(μ, ν) ≤ d_TV(μ, ν)^{1/2}` (Dashti and Stuart, Lemma 7.12, second inequality), with
  `d_TV = sup_B |μ(B) - ν(B)|` the supremum distance
  `MathlibExt.Probability.TotalVariationDistance.totalVariationDist`; hence
  `hellingerDist_le_one`; and `totalVariationDist_div_sqrt_two_le_hellingerDist`, the reverse
  comparison `d_TV(μ, ν)/√2 ≤ d_Hell(μ, ν)` (Lemma 7.12, first inequality).
* `norm_integral_sub_integral_le_hellingerDist`: the Hellinger distance controls differences of
  expectations, `‖E^μ f - E^ν f‖ ≤ 2 (E^μ ‖f‖² + E^ν ‖f‖²)^{1/2} d_Hell(μ, ν)` (Lemma 7.14).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.HellingerDistance

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hellinger distance.** For finite measures `μ` and `ν` (in practice probability measures),
`d_Hell(μ, ν)` is the square root of
`½ ∫ (√(dμ/dζ) - √(dν/dζ))² dζ` with `ζ = μ + ν` (Dashti and Stuart, *The Bayesian Approach to
Inverse Problems*, arXiv:1302.6989v4, Section 7.2.4, Definition 7.11, with reference measure
`μ + ν`). The definition accepts any measures, but for infinite ones the integral may diverge
and the value, which then follows Mathlib's convention for non-integrable functions, is not
meaningful. -/
noncomputable def hellingerDist (μ ν : Measure Ω) : ℝ :=
  √((1 / 2 : ℝ) * ∫ x, (√((μ.rnDeriv (μ + ν) x).toReal) - √((ν.rnDeriv (μ + ν) x).toReal)) ^ 2
    ∂(μ + ν))

/-- **The Hellinger distance is nonnegative.** -/
theorem hellingerDist_nonneg (μ ν : Measure Ω) : 0 ≤ hellingerDist μ ν :=
  Real.sqrt_nonneg _

/-- **The Hellinger distance is symmetric.** `d_Hell(μ, ν) = d_Hell(ν, μ)`. -/
theorem hellingerDist_comm (μ ν : Measure Ω) : hellingerDist μ ν = hellingerDist ν μ := by
  unfold hellingerDist
  rw [add_comm ν μ]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only
  ring

/-- **The Hellinger distance from a measure to itself is zero.** -/
theorem hellingerDist_self (μ : Measure Ω) : hellingerDist μ μ = 0 := by
  simp [hellingerDist]

/-- Pointwise identity behind the change of reference measure: with `h ≥ 0`,
`h (√a - √b)² = (√(h a) - √(h b))²` (for any real `a`, `b`). -/
private lemma mul_sqrt_sub_sq {h : ℝ} (a b : ℝ) (hh : 0 ≤ h) :
    h * (√a - √b) ^ 2 = (√(h * a) - √(h * b)) ^ 2 := by
  rw [Real.sqrt_mul hh, Real.sqrt_mul hh]
  have : (√h) ^ 2 = h := Real.sq_sqrt hh
  nlinarith [this]

/-- **Hellinger distance through densities against any dominating measure.** If
`μ = ρ.withDensity f` and `ν = ρ.withDensity g`, with `ρ` σ-finite and `f`, `g` measurable and
finite `ρ`-almost everywhere, then `d_Hell(μ, ν) = (½ ∫ (√f - √g)² dρ)^{1/2}`. This is
Definition 7.11 of Dashti and Stuart (arXiv:1302.6989v4, Section 7.2.4) with reference measure
`ρ`, and shows that the value does not depend on the dominating measure. The identity holds for
every σ-finite `ρ`; it is meaningful when `μ` and `ν` are finite measures. -/
theorem hellingerDist_withDensity {ρ : Measure Ω} [SigmaFinite ρ] {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hf_top : ∀ᵐ x ∂ρ, f x ≠ ∞)
    (hg_top : ∀ᵐ x ∂ρ, g x ≠ ∞) :
    hellingerDist (ρ.withDensity f) (ρ.withDensity g) =
      √((1 / 2 : ℝ) * ∫ x, (√((f x).toReal) - √((g x).toReal)) ^ 2 ∂ρ) := by
  have hfg_top : ∀ᵐ x ∂ρ, (f + g) x ≠ ∞ := by
    filter_upwards [hf_top, hg_top] with x h1 h2
    simp [Pi.add_apply, ENNReal.add_eq_top, h1, h2]
  have hsum : ρ.withDensity f + ρ.withDensity g = ρ.withDensity (f + g) :=
    (withDensity_add_left hf g).symm
  have : SigmaFinite (ρ.withDensity (f + g)) := SigmaFinite.withDensity_of_ne_top hfg_top
  have : SigmaFinite (ρ.withDensity f) := SigmaFinite.withDensity_of_ne_top hf_top
  have : SigmaFinite (ρ.withDensity g) := SigmaFinite.withDensity_of_ne_top hg_top
  set a := (ρ.withDensity f).rnDeriv (ρ.withDensity (f + g))
  set b := (ρ.withDensity g).rnDeriv (ρ.withDensity (f + g))
  -- densities of `μ` and `ν` with respect to `ρ`, recovered from those against `ζ`
  have hacf : ρ.withDensity f ≪ ρ.withDensity (f + g) := by
    rw [← hsum]; exact Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hacg : ρ.withDensity g ≪ ρ.withDensity (f + g) := by
    rw [← hsum]; exact Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have recover {u : Ω → ℝ≥0∞} [SigmaFinite (ρ.withDensity u)] (hu : Measurable u)
      (hac : ρ.withDensity u ≪ ρ.withDensity (f + g)) :
      (f + g) * (ρ.withDensity u).rnDeriv (ρ.withDensity (f + g)) =ᵐ[ρ] u := by
    rw [mul_comm]
    exact (Filter.EventuallyEq.rfl.mul (Measure.rnDeriv_withDensity ρ (hf.add hg)).symm).trans
      ((Measure.rnDeriv_mul_rnDeriv hac).trans (Measure.rnDeriv_withDensity ρ hu))
  unfold hellingerDist
  rw [hsum]
  congr 2
  rw [integral_withDensity_eq_integral_toReal_smul (hf.add hg)
    (by filter_upwards [hfg_top] with x hx using lt_top_iff_ne_top.2 hx)]
  refine integral_congr_ae ?_
  filter_upwards [recover hf hacf, recover hg hacg] with x h1 h2
  simp only [smul_eq_mul]
  rw [mul_sqrt_sub_sq _ _ ENNReal.toReal_nonneg,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  have e1 : (f + g) x * a x = f x := h1
  have e2 : (f + g) x * b x = g x := h2
  rw [e1, e2]

open MathlibExt.Probability.TotalVariationDistance MathlibExt.InformationTheory.MeasurePinsker in
private lemma integral_abs_sub_rnDeriv_eq_two_mul_totalVariationDist (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) =
      2 * totalVariationDist μ ν := by
  set ζ := μ + ν
  have hμ : μ ≪ ζ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ ζ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  set a : Ω → ℝ := fun x ↦ (μ.rnDeriv ζ x).toReal
  set b : Ω → ℝ := fun x ↦ (ν.rnDeriv ζ x).toReal
  have ha : Integrable a ζ := Measure.integrable_toReal_rnDeriv
  have hb : Integrable b ζ := Measure.integrable_toReal_rnDeriv
  have hint : Integrable (fun x ↦ |a x - b x|) ζ := (ha.sub hb).abs
  have hset (B : Set Ω) : ∫ x in B, a x - b x ∂ζ = μ.real B - ν.real B := by
    rw [integral_sub ha.integrableOn hb.integrableOn, Measure.setIntegral_toReal_rnDeriv hμ,
      Measure.setIntegral_toReal_rnDeriv hν]
  apply le_antisymm
  · -- Split at the set where the density difference is nonpositive.
    set s : Set Ω := {x | a x ≤ b x}
    have hs : MeasurableSet s := measurableSet_le (by fun_prop) (by fun_prop)
    rw [← integral_add_compl hs hint,
      setIntegral_congr_fun hs (g := fun x ↦ -(a x - b x))
        (fun _ hx ↦ abs_of_nonpos (sub_nonpos.mpr hx)),
      setIntegral_congr_fun hs.compl (g := fun x ↦ a x - b x)
        (fun _ hx ↦ abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))),
      integral_neg, hset, hset]
    have h1 := abs_sub_le_totalVariationDist (μ := μ) (ν := ν) hs
    have h2 := abs_sub_le_totalVariationDist (μ := μ) (ν := ν) hs.compl
    rw [abs_le] at h1 h2
    linarith [h1.1, h2.2]
  · -- Each event and its complement give the same absolute mass difference.
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine ciSup_le fun ⟨B, hB⟩ ↦ ?_
    change |μ.real B - ν.real B| ≤ _
    have bound (s : Set Ω) : |μ.real s - ν.real s| ≤ ∫ x in s, |a x - b x| ∂ζ := by
      rw [← hset]
      exact abs_integral_le_integral_abs
    have hc := bound Bᶜ
    rw [probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hB,
      sub_sub_sub_cancel_left, abs_sub_comm] at hc
    linarith [bound B, integral_add_compl hB hint]

open MathlibExt.Probability.TotalVariationDistance in
/-- **Hellinger is at most the square root of total variation.** For probability measures,
`d_Hell(μ, ν) ≤ d_TV(μ, ν)^{1/2}`, where `d_TV(μ, ν) = sup_B |μ(B) - ν(B)|` (Dashti and Stuart,
*The Bayesian Approach to Inverse Problems*, arXiv:1302.6989v4, Lemma 7.12, second inequality;
their `d_TV = ½ ∫ |dμ/dζ - dν/dζ| dζ` is at most this supremum, which is all the proof needs).
The proof bounds `(√a - √b)²` by `|a - b|` and splits `∫ |a - b|` along `{a ≤ b}`. -/
theorem hellingerDist_le_sqrt_totalVariationDist (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : hellingerDist μ ν ≤ √(totalVariationDist μ ν) := by
  set ζ := μ + ν
  set a : Ω → ℝ := fun x ↦ (μ.rnDeriv ζ x).toReal
  set b : Ω → ℝ := fun x ↦ (ν.rnDeriv ζ x).toReal
  have ha : Integrable a ζ := Measure.integrable_toReal_rnDeriv
  have hb : Integrable b ζ := Measure.integrable_toReal_rnDeriv
  have key : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (p - q) ^ 2 ≤ |p ^ 2 - q ^ 2| := by
    intro p q hp hq
    rw [show p ^ 2 - q ^ 2 = (p - q) * (p + q) by ring, abs_mul,
      abs_of_nonneg (add_nonneg hp hq), ← sq_abs]
    have h : |p - q| ≤ p + q := by rw [abs_le]; constructor <;> linarith
    calc |p - q| ^ 2 = |p - q| * |p - q| := sq _
      _ ≤ |p - q| * (p + q) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hpt : ∀ x, (√(a x) - √(b x)) ^ 2 ≤ |a x - b x| := by
    intro x
    have := key (√(a x)) (√(b x)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg] at this
  have hint : Integrable (fun x ↦ |a x - b x|) ζ := (ha.sub hb).abs
  unfold hellingerDist
  refine Real.sqrt_le_sqrt ?_
  calc (1 / 2 : ℝ) * ∫ x, (√(a x) - √(b x)) ^ 2 ∂ζ ≤ (1 / 2) * ∫ x, |a x - b x| ∂ζ := by
        exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint
          (Filter.Eventually.of_forall hpt)) (by norm_num)
    _ = totalVariationDist μ ν := by
        rw [integral_abs_sub_rnDeriv_eq_two_mul_totalVariationDist μ ν]; ring

-- The weight is constant for total variation and the norm of the integrand for expectations.
private lemma integral_abs_sub_rnDeriv_mul_norm_le_hellingerDist {E : Type*}
    [NormedAddCommGroup E] (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : Ω → E) (hμf : MemLp f 2 μ) (hνf : MemLp f 2 ν) :
    ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| * ‖f x‖ ∂(μ + ν) ≤
      2 * √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * hellingerDist μ ν := by
  set ζ := μ + ν
  set a : Ω → ℝ := fun x ↦ (μ.rnDeriv ζ x).toReal
  set b : Ω → ℝ := fun x ↦ (ν.rnDeriv ζ x).toReal
  have ha0 : ∀ x, 0 ≤ a x := fun _ ↦ ENNReal.toReal_nonneg
  have hb0 : ∀ x, 0 ≤ b x := fun _ ↦ ENNReal.toReal_nonneg
  set X := ∫ x, (√(a x) - √(b x)) ^ 2 ∂ζ
  have hH : hellingerDist μ ν = √((1 / 2 : ℝ) * X) := rfl
  have hX0 : 0 ≤ X := integral_nonneg fun _ ↦ sq_nonneg _
  -- The densities sum to one, so both squared factors are bounded by two.
  have hab : ∀ᵐ x ∂ζ, a x + b x = 1 := by
    filter_upwards [(Measure.rnDeriv_add μ ν ζ).symm.trans (Measure.rnDeriv_self ζ),
      Measure.rnDeriv_ne_top μ ζ, Measure.rnDeriv_ne_top ν ζ] with x hx hμ hν
    exact (ENNReal.toReal_add hμ hν).symm.trans ((congrArg ENNReal.toReal hx).trans
      ENNReal.toReal_one)
  have hdom : ∀ᵐ x ∂ζ, (√(a x) - √(b x)) ^ 2 ≤ 2 ∧ (√(a x) + √(b x)) ^ 2 ≤ 2 := by
    filter_upwards [hab] with x hx
    have e1 := Real.sq_sqrt (ha0 x); have e2 := Real.sq_sqrt (hb0 x)
    constructor <;> nlinarith [sq_nonneg (√(a x) + √(b x)), sq_nonneg (√(a x) - √(b x))]
  have hm : Integrable (fun x ↦ (√(a x) - √(b x)) ^ 2) ζ := by
    refine (integrable_const (2 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hdom] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx.1
  -- Combine the two second moments into one integral against `ζ`.
  have hfμ : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := hμf.integrable_norm_pow two_ne_zero
  have hfν : Integrable (fun x ↦ ‖f x‖ ^ 2) ν := hνf.integrable_norm_pow two_ne_zero
  have hG2 : Integrable (fun x ↦ ‖f x‖ ^ 2) ζ := hfμ.add_measure hfν
  rw [← integral_add_measure hfμ hfν]
  set S := ∫ x, ‖f x‖ ^ 2 ∂ζ
  have hS0 : 0 ≤ S := integral_nonneg fun _ ↦ sq_nonneg _
  -- `∫ |a - b| ‖f‖ ≤ (t/2) X + S/t` for every `t > 0`
  set N := ∫ x, |a x - b x| * ‖f x‖ ∂ζ
  have hbound : ∀ t > 0, N ≤ t / 2 * X + 1 / t * S := by
    intro t ht
    have hpt : ∀ᵐ x ∂ζ, |a x - b x| * ‖f x‖ ≤
        t / 2 * (√(a x) - √(b x)) ^ 2 + 1 / t * ‖f x‖ ^ 2 := by
      filter_upwards [hdom] with x hx
      have hfac : a x - b x = (√(a x) - √(b x)) * (√(a x) + √(b x)) := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (ha0 x), Real.sq_sqrt (hb0 x)]
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        mul_assoc, ← sq_abs]
      set u := |√(a x) - √(b x)|
      set v := (√(a x) + √(b x)) * ‖f x‖
      have hv : v ^ 2 ≤ 2 * ‖f x‖ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
      calc u * v ≤ ((t * u) ^ 2 + v ^ 2) / (2 * t) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (t * u - v)]
        _ ≤ ((t * u) ^ 2 + 2 * ‖f x‖ ^ 2) / (2 * t) := by gcongr
        _ = t / 2 * u ^ 2 + 1 / t * ‖f x‖ ^ 2 := by field_simp
    calc ∫ x, |a x - b x| * ‖f x‖ ∂ζ
        ≤ ∫ x, (t / 2 * (√(a x) - √(b x)) ^ 2 + 1 / t * ‖f x‖ ^ 2) ∂ζ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
            ((hm.const_mul _).add (hG2.const_mul _)) hpt
      _ = t / 2 * X + 1 / t * S := by
          rw [integral_add (hm.const_mul _) (hG2.const_mul _), integral_const_mul,
            integral_const_mul]
  -- optimise over `t`
  rw [hH]
  rcases hX0.eq_or_lt with hX | hX
  · rw [← hX]; simp only [mul_zero, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have := hbound ((S + 1) / ε) (by positivity)
    rw [← hX] at this
    have : 1 / ((S + 1) / ε) * S ≤ ε := by
      rw [one_div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS]; simp only [Real.sqrt_zero, mul_zero, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have := hbound (ε / (X + 1)) (by positivity)
    rw [← hS] at this
    have : ε / (X + 1) / 2 * X ≤ ε := by
      rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  set h := √((1 / 2 : ℝ) * X)
  set σ := √S
  have hh : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hσ : 0 < σ := Real.sqrt_pos.2 hS
  have eh : h ^ 2 = (1 / 2) * X := Real.sq_sqrt (by positivity)
  have eσ : σ ^ 2 = S := Real.sq_sqrt hS0
  have := hbound (σ / h) (by positivity)
  have hval : σ / h / 2 * X + 1 / (σ / h) * S = 2 * σ * h := by
    rw [← eσ, show X = 2 * h ^ 2 by linarith]; field_simp; ring
  linarith

open MathlibExt.Probability.TotalVariationDistance in
/-- **Total variation is at most `√2` times Hellinger.** For probability measures,
`d_TV(μ, ν) / √2 ≤ d_Hell(μ, ν)`, where `d_TV(μ, ν) = sup_B |μ(B) - ν(B)|` (Dashti and Stuart,
*The Bayesian Approach to Inverse Problems*, arXiv:1302.6989v4, Lemma 7.12, first inequality).
Instead of the Cauchy–Schwarz inequality of the source, the proof integrates the pointwise bound
`|√a - √b| (√a + √b) ≤ (t/2)(√a - √b)² + (1/(2t))(√a + √b)²` and optimises over `t > 0`. -/
theorem totalVariationDist_div_sqrt_two_le_hellingerDist (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalVariationDist μ ν / √2 ≤ hellingerDist μ ν := by
  have h := integral_abs_sub_rnDeriv_mul_norm_le_hellingerDist μ ν (fun _ ↦ (1 : ℝ))
    (memLp_const _) (memLp_const _)
  simp only [norm_one, one_pow, mul_one, integral_const, probReal_univ, one_smul,
    one_add_one_eq_two, integral_abs_sub_rnDeriv_eq_two_mul_totalVariationDist] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **The Hellinger distance controls expectations.** For probability measures `μ`, `ν` and
`f` with values in a real Banach space and finite second moments under both,
`‖E^μ f - E^ν f‖ ≤ 2 (E^μ ‖f‖² + E^ν ‖f‖²)^{1/2} d_Hell(μ, ν)` (Dashti and Stuart,
*The Bayesian Approach to Inverse Problems*, arXiv:1302.6989v4, Lemma 7.14, first statement;
there the underlying space is a separable Banach space, which the proof does not use). Instead of
the Cauchy–Schwarz inequality of the source, the proof integrates
`|√a - √b| (√a + √b) ‖f‖ ≤ (t/2)(√a - √b)² + (1/(2t))(√a + √b)² ‖f‖²` and optimises over
`t > 0`. -/
theorem norm_integral_sub_integral_le_hellingerDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : Ω → E) (hμf : MemLp f 2 μ) (hνf : MemLp f 2 ν) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤
      2 * √(∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) * hellingerDist μ ν := by
  set ζ := μ + ν
  have hμ : μ ≪ ζ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ ζ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  -- the difference of expectations as an integral against `ζ`
  have haf1 := (integrable_rnDeriv_smul_iff hμ).2 (hμf.integrable one_le_two)
  have hbf1 := (integrable_rnDeriv_smul_iff hν).2 (hνf.integrable one_le_two)
  refine le_trans ?_ (integral_abs_sub_rnDeriv_mul_norm_le_hellingerDist μ ν f hμf hνf)
  rw [← integral_rnDeriv_smul hμ, ← integral_rnDeriv_smul hν,
    ← integral_sub haf1 hbf1]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards with x
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]

open MathlibExt.Probability.TotalVariationDistance in
/-- **The Hellinger distance between probability measures is at most one** (Dashti and Stuart,
arXiv:1302.6989v4, the remark after (7.21)). -/
theorem hellingerDist_le_one (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : hellingerDist μ ν ≤ 1 :=
  (hellingerDist_le_sqrt_totalVariationDist μ ν).trans
    (Real.sqrt_le_one.2 (totalVariationDist_le_one))

end MathlibExt.Probability.HellingerDistance
