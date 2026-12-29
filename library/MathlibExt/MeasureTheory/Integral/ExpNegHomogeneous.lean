/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The integral of `exp (-g)` for a positively homogeneous `g`

For a nonnegative, measurable function `g` on a finite-dimensional real normed space `E`, with
`g (t • y) = t * g y` for `t > 0`, the integral of `exp (-g)` against a Haar measure `μ` is
`(dim E)! * μ {g ≤ 1}`. Layers of `exp (-g)` are the sublevel sets `{g ≤ t}`, which are the
dilates `t • {g ≤ 1}`, of measure `t ^ dim E * μ {g ≤ 1}`, and the Gamma integral
`∫ t ^ n * exp (-t) = n!` sums them up.

## Main results

* `MathlibExt.MeasureTheory.lintegral_exp_neg_of_homogeneous`: the identity above.

The identity is derived here. It is the device that turns the volume of the polar body of a
translate of a convex body into an integral of an exponential, which is a moment-generating
function of the translation.
-/

@[expose] public section

open MeasureTheory Set ENNReal Module
open scoped Pointwise

namespace MathlibExt.MeasureTheory

-- The Gamma integral: `∫ t ^ n * exp (-t) = n!` over the positive reals.
theorem lintegral_pow_mul_exp_neg (n : ℕ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ n * Real.exp (-t)) = (n.factorial : ℝ≥0∞) := by
  have hint := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  have h := Real.Gamma_eq_integral (s := (n : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  have e : ∀ t : ℝ, Real.exp (-t) * t ^ ((n : ℝ) + 1 - 1) = t ^ n * Real.exp (-t) := by
    intro t
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  simp_rw [e] at h hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => by
      have : 0 < t := ht
      positivity)), ← h]
  simp

-- The closed half-line `[a, ∞)` and the open one agree off a null set, within the positive reals.
private theorem ae_Ici_inter_Ioi {a : ℝ} (ha : 0 ≤ a) :
    (Ici a ∩ Ioi 0 : Set ℝ) =ᵐ[volume] Ioi a := by
  rcases ha.eq_or_lt with h | h
  · subst h
    have : (Ici (0 : ℝ) ∩ Ioi 0 : Set ℝ) = Ioi 0 := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioi]; exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
    rw [this]
  · have : (Ici a ∩ Ioi 0 : Set ℝ) = Ici a := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioi]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', lt_of_lt_of_le h h'⟩⟩
    rw [this]
    exact Ioi_ae_eq_Ici.symm

-- `exp (-a)` is the integral of `exp (-t)` over the levels `t ≥ a`, for `a ≥ 0`.
private theorem lintegral_exp_neg_levels {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioi (0 : ℝ), (Ici a).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t =
      ENNReal.ofReal (Real.exp (-a)) := by
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    setLIntegral_congr (ae_Ici_inter_Ioi ha),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t _ =>
        (Real.exp_pos _).le)),
    integral_exp_neg_Ioi]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

-- The sublevel set at level `t > 0` of a positively homogeneous function is a dilate of the one at
-- level `1`.
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sublevel_eq_smul {g : E → ℝ} (hs : ∀ t : ℝ, 0 < t → ∀ y, g (t • y) = t * g y) {t : ℝ}
    (ht : 0 < t) : {y | g y ≤ t} = t • {y | g y ≤ 1} := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  simp only [mem_ofPred_eq]
  rw [hs t⁻¹ (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_one]

/-- **The integral of `exp (-g)` for a positively homogeneous `g`.** Let `E` be a finite-dimensional
real normed space with an additive Haar measure `μ`, and let `g : E → ℝ` be measurable and
nonnegative, with `g (t • y) = t * g y` for all `t > 0` and `y`. Then the integral of `exp (-g)` is
`n!` times the measure of the sublevel set `{g ≤ 1}`, where `n` is the dimension of `E`; both sides
can be infinite.

Source: derived here. -/
theorem lintegral_exp_neg_of_homogeneous (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → ℝ}
    (hg : Measurable g) (h0 : ∀ y, 0 ≤ g y) (hs : ∀ t : ℝ, 0 < t → ∀ y, g (t • y) = t * g y) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-g y)) ∂μ =
      (finrank ℝ E).factorial * μ {y | g y ≤ 1} := by
  have hmeas : Measurable (fun p : E × ℝ =>
      (Ici (g p.1)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) p.2) := by
    have hset : MeasurableSet {p : E × ℝ | g p.1 ≤ p.2} :=
      measurableSet_le (hg.comp measurable_fst) measurable_snd
    have : (fun p : E × ℝ => (Ici (g p.1)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) p.2)
        = {p : E × ℝ | g p.1 ≤ p.2}.indicator
            (fun p => ENNReal.ofReal (Real.exp (-p.2))) := by
      ext p; simp [Set.indicator_apply]
    rw [this]
    exact (by fun_prop : Measurable fun p : E × ℝ =>
      ENNReal.ofReal (Real.exp (-p.2))).indicator hset
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (-g y)) ∂μ
      = ∫⁻ y, (∫⁻ t in Ioi (0 : ℝ),
          (Ici (g y)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t) ∂μ := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_exp_neg_levels (h0 y)]
    _ = ∫⁻ t in Ioi (0 : ℝ), (∫⁻ y,
          (Ici (g y)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t ∂μ) := by
        refine lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ))) ?_
        exact hmeas.aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ finrank ℝ E * Real.exp (-t)) *
          μ {y | g y ≤ 1} := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht' : 0 < t := ht
        have hin : ∫⁻ y, (Ici (g y)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t ∂μ =
            ENNReal.ofReal (Real.exp (-t)) * μ {y | g y ≤ t} := by
          have : (fun y => (Ici (g y)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t) =
              {y | g y ≤ t}.indicator (fun _ => ENNReal.ofReal (Real.exp (-t))) := by
            ext y; simp [Set.indicator_apply]
          rw [this, lintegral_indicator (measurableSet_le hg measurable_const), setLIntegral_const]
        rw [hin, sublevel_eq_smul hs ht', Measure.addHaar_smul, abs_of_pos (pow_pos ht' _),
          ENNReal.ofReal_mul (by positivity)]
        ring
    _ = (finrank ℝ E).factorial * μ {y | g y ≤ 1} := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_pow_mul_exp_neg]

end MathlibExt.MeasureTheory
