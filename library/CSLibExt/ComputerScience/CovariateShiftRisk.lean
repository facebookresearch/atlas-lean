/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.WithDensity
import CSLibExt.MachineLearning.Sampling.MonteCarlo


/-!
# Importance-weighted risk under covariate shift

The target risk of a fixed predictor equals its source risk weighted by the input-density
ratio.

* `integral_loss_eq_integral_density_ratio_mul` (**importance-weighted risk**): for source
  and target feature probability laws with measurable densities `pX`, `qX` against
  Lebesgue measure, with the target law absolutely continuous with respect to the source
  law and with Markov conditional label laws agreeing `QX`-almost everywhere, the
  target mean of a nonnegative loss with measurable predictor and measurable composed
  loss, integrable under the target joint law, equals its source mean weighted by
  `qX / pX`.

## References

* Berkeley STAT 260, Lecture 20, Assumption 1.1 and §1.1, equations (3), (5)–(7),
  <https://www.stat.berkeley.edu/~jsteinhardt/stat260/notes/lect20.pdf>
* M. Sugiyama, M. Krauledat and K.-R. Müller, *Covariate Shift Adaptation by Importance
  Weighted Cross Validation*, JMLR 8 (2007), §2.1, equations (1)–(3), and §3, proof of
  Lemma 1, <https://www.jmlr.org/papers/volume8/sugiyama07a/sugiyama07a.pdf>
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Cslib.MachineLearning.Sampling

/-- A law with density `q` against a base measure is the law with density `p` against the
same base measure, weighted by the ratio `q / p` (zero where `p` vanishes), when both
densities are measurable and the `q` law is absolutely continuous with respect to the `p`
law. -/
private theorem withDensity_density_ratio {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {p q : α → ℝ≥0} (hp : Measurable p) (hq : Measurable q)
    {PX QX : Measure α} (hPX : PX = μ.withDensity (fun x ↦ (p x : ℝ≥0∞)))
    (hQX : QX = μ.withDensity (fun x ↦ (q x : ℝ≥0∞))) (hac : QX ≪ PX) :
    QX = PX.withDensity (fun x ↦ (((q x / p x : ℝ≥0)) : ℝ≥0∞)) := by
  have hpE : Measurable (fun x ↦ (p x : ℝ≥0∞)) := hp.coe_nnreal_ennreal
  have hqE : Measurable (fun x ↦ (q x : ℝ≥0∞)) := hq.coe_nnreal_ennreal
  have hwE : Measurable (fun x ↦ (((q x / p x : ℝ≥0)) : ℝ≥0∞)) :=
    (hq.div hp).coe_nnreal_ennreal
  have hSm : MeasurableSet (p ⁻¹' {0}) := hp (measurableSet_singleton 0)
  have hPS : PX (p ⁻¹' {0}) = 0 := by
    rw [hPX, withDensity_apply _ hSm]
    refine (setLIntegral_eq_zero_iff hSm hpE).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    exact ENNReal.coe_eq_zero.mpr (by simpa using hx)
  have hQS : QX (p ⁻¹' {0}) = 0 := hac hPS
  have hsupp : ∀ᵐ x ∂μ, x ∈ p ⁻¹' {0} → q x = 0 := by
    have hQX0 : ∫⁻ a in p ⁻¹' {0}, (q a : ℝ≥0∞) ∂μ = 0 := by
      have h := hQS
      rw [hQX, withDensity_apply _ hSm] at h
      exact h
    have h0 := (setLIntegral_eq_zero_iff hSm hqE).mp hQX0
    filter_upwards [h0] with x hx
    exact fun hmem => ENNReal.coe_eq_zero.mp (hx hmem)
  have hmul : (fun x ↦ (p x : ℝ≥0∞)) * (fun x ↦ (((q x / p x : ℝ≥0)) : ℝ≥0∞))
      =ᵐ[μ] (fun x ↦ (q x : ℝ≥0∞)) := by
    filter_upwards [hsupp] with x hx
    by_cases hpx : p x = 0
    · have hqx : q x = 0 := hx (by simp [hpx])
      have e0 : ((0 : ℝ≥0) : ℝ≥0∞) = 0 := ENNReal.coe_eq_zero.mpr rfl
      simp only [Pi.mul_apply, hpx, hqx, zero_div, e0, zero_mul]
    · have hdiv : p x * (q x / p x) = q x := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpx]
      simp only [Pi.mul_apply, ← ENNReal.coe_mul, hdiv]
  rw [hPX, hQX, ← withDensity_mul _ hpE hwE]
  exact (withDensity_congr_ae hmul).symm

-- The hypotheses `hf`, `hL`, `hL0` and `hLfinite` belong to the wanted statement and are
-- kept, but the proof does not use them: the identity follows from the change of measure in
-- `integral_weight_mul` applied to the joint laws. The unused-variables linter is off for
-- this reason.
set_option linter.unusedVariables false in
/-- **Importance-weighted risk under covariate shift.** Let `PX` and `QX` be source and
target probability laws on real feature vectors, with finite nonnegative density versions
`pX` and `qX` relative to Lebesgue measure. Let `κP` and `κQ` be their conditional binary
label laws, so the joint laws are `PX ⊗ₘ κP` and `QX ⊗ₘ κQ`. Assume `QX ≪ PX` and that
the conditional laws agree `QX`-almost everywhere. For a fixed measurable predictor `f`,
suppose the composed loss `ℓ(x, y, f(x))` is measurable, nonnegative, and integrable under
the target joint law. Its target mean equals its source mean weighted by `qX(x) / pX(x)`.

The labels `Fin 2` represent `{0, 1}`. Nonnegative real densities are finite versions of
the densities; changes on Lebesgue-null sets do not change either feature law. Division
in `ℝ≥0` gives a finite weight and sets it to zero where `pX = 0`, a source-null set.
Absolute continuity ensures that no target mass is lost there. This is a population
identity, using the change of measure in `integral_weight_mul`.

Sources: Berkeley STAT 260, Lecture 20, Assumption 1.1 and §1.1, equations (3), (5)–(7),
<https://www.stat.berkeley.edu/~jsteinhardt/stat260/notes/lect20.pdf>;
M. Sugiyama, M. Krauledat and K.-R. Müller, *Covariate Shift Adaptation by Importance
Weighted Cross Validation*, JMLR 8 (2007), §2.1, equations (1)–(3), and §3, proof of Lemma 1,
<https://www.jmlr.org/papers/volume8/sugiyama07a/sugiyama07a.pdf>. -/
public theorem integral_loss_eq_integral_density_ratio_mul {d : ℕ}
    {Prediction : Type*} [MeasurableSpace Prediction]
    (PX QX : Measure (Fin d → ℝ)) [IsProbabilityMeasure PX] [IsProbabilityMeasure QX]
    (pX qX : (Fin d → ℝ) → ℝ≥0) (hpX : Measurable pX) (hqX : Measurable qX)
    (hPX : PX = volume.withDensity (fun x ↦ (pX x : ℝ≥0∞)))
    (hQX : QX = volume.withDensity (fun x ↦ (qX x : ℝ≥0∞)))
    (hac : QX ≪ PX) (κP κQ : Kernel (Fin d → ℝ) (Fin 2))
    [IsMarkovKernel κP] [IsMarkovKernel κQ] (hcov : κP =ᵐ[QX] κQ)
    (f : (Fin d → ℝ) → Prediction) (hf : Measurable f)
    (ℓ : (Fin d → ℝ) → Fin 2 → Prediction → ℝ)
    (hL : Measurable (fun z : (Fin d → ℝ) × Fin 2 ↦ ℓ z.1 z.2 (f z.1)))
    (hL0 : ∀ z : (Fin d → ℝ) × Fin 2, 0 ≤ ℓ z.1 z.2 (f z.1))
    (hLfinite : Integrable (fun z ↦ ℓ z.1 z.2 (f z.1)) (QX ⊗ₘ κQ)) :
    ∫ z, ℓ z.1 z.2 (f z.1) ∂(QX ⊗ₘ κQ) =
      ∫ z, ((qX z.1 / pX z.1 : ℝ≥0) : ℝ) * ℓ z.1 z.2 (f z.1) ∂(PX ⊗ₘ κP)
    := by
  have hwE : Measurable (fun x : Fin d → ℝ ↦ (((qX x / pX x : ℝ≥0)) : ℝ≥0∞)) :=
    (hqX.div hpX).coe_nnreal_ennreal
  have hwE' : Measurable
      (fun z : (Fin d → ℝ) × Fin 2 ↦ (((qX z.1 / pX z.1 : ℝ≥0)) : ℝ≥0∞)) :=
    hwE.comp measurable_fst
  have hwfin' : ∀ᵐ z ∂(PX ⊗ₘ κP), (((qX z.1 / pX z.1 : ℝ≥0)) : ℝ≥0∞) < ∞ :=
    Filter.Eventually.of_forall fun z => ENNReal.coe_lt_top
  have hQX_eq : QX = PX.withDensity (fun x ↦ (((qX x / pX x : ℝ≥0)) : ℝ≥0∞)) :=
    withDensity_density_ratio volume hpX hqX hPX hQX hac
  have hcompQ : QX ⊗ₘ κQ = QX ⊗ₘ κP := (Measure.compProd_congr hcov).symm
  have hcompW : (PX.withDensity (fun x ↦ (((qX x / pX x : ℝ≥0)) : ℝ≥0∞))) ⊗ₘ κP
      = (PX ⊗ₘ κP).withDensity (fun z ↦ (((qX z.1 / pX z.1 : ℝ≥0)) : ℝ≥0∞)) :=
    Measure.withDensity_compProd hwE
  rw [hcompQ, hQX_eq, hcompW, ← integral_weight_mul hwE' hwfin']
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp

end Cslib.MachineLearning.Sampling
