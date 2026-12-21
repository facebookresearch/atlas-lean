/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!
# Schottky shot-noise formula

For any real carrier charge `q`, positive arrival rate `r > 0`, and real memory parameter `T`, a
measurable nonnegative response `g` with integrable response and square and positive DC integral
on `[0, T]`,
produces an integrable and square-integrable filtered current. Its mean is `q * r * G` and
its variance is `q ^ 2 * r * G₂`. Campbell's formula and Mecke's equation give the first and
second moments. A reflection transports the filter integrals to the memory interval.
Unit DC gain gives Schottky's formula in terms of equivalent noise bandwidth.

No separate `q ≠ 0`, `0 < T`, or outside-`[0, T]` vanishing assumption on `g` is needed (the
intensity is already restricted to `[t - T, t]`); `_hg_pos : 0 < ∫ u in Icc 0 T, g u` is
retained with a leading underscore so the denominator `2 * G ^ 2` of `B` is nonzero.

Sources: G. Last and M. Penrose, *Lectures on the Poisson Process* (21 August 2017),
Proposition 2.7, Theorem 4.1 and Eq. (4.26); MIT Department of Physics, *Johnson Noise and
Shot Noise* (Junior Lab guide, 2016–2017), Eq. (16); W. Schottky, *Über spontane
Stromschwankungen in verschiedenen Elektrizitätsleitern*, Annalen der Physik 362(23),
541–567 (1918), doi:10.1002/andp.19183622304.
-/

open MeasureTheory ProbabilityTheory Set

open MathlibExt.Probability.PoissonPointProcess
open scoped ENNReal

namespace MathlibExt.Physics

private theorem second_lintegral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ η, (∫⁻ x, f x ∂η) ^ 2 ∂poissonPointProcess μ) =
      (∫⁻ x, f x ∂μ) ^ 2 + ∫⁻ x, f x ^ 2 ∂μ := by
  have hh : Measurable (Function.uncurry fun x (η : Measure ℝ) =>
      f x * ∫⁻ y, f y ∂η) :=
    (hf.comp measurable_fst).mul ((Measure.measurable_lintegral hf).comp measurable_snd)
  have hm := lintegral_lintegral_mecke μ hh
  simp only [lintegral_mul_const _ hf, ← pow_two] at hm
  rw [hm]
  simp_rw [lintegral_add_measure, lintegral_dirac' _ hf, mul_add,
    lintegral_add_right _ measurable_const,
    lintegral_const_mul _ (Measure.measurable_lintegral hf),
    lintegral_lintegral μ hf, lintegral_const, measure_univ, mul_one]
  rw [lintegral_add_left (hf.mul_const _), lintegral_mul_const _ hf]
  simp only [pow_two]

private theorem pairing_first (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hi : Integrable f μ) :
    Integrable (fun η : Measure ℝ => ∫ x, f x ∂η) (poissonPointProcess μ) ∧
      (∫ η, ∫ x, f x ∂η ∂poissonPointProcess μ) = ∫ x, f x ∂μ := by
  let F := fun η : Measure ℝ => ∫⁻ x, ENNReal.ofReal (f x) ∂η
  have hF : Measurable F := Measure.measurable_lintegral hf.ennreal_ofReal
  have hfin : ∫⁻ η, F η ∂poissonPointProcess μ ≠ ⊤ := by
    rw [lintegral_lintegral μ hf.ennreal_ofReal]
    exact (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
      (ae_of_all _ hn)).2 hi
  have heq : (fun η : Measure ℝ => ∫ x, f x ∂η) = fun η => (F η).toReal := by
    funext η
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable
  rw [heq]
  refine ⟨integrable_toReal_of_lintegral_ne_top hF.aemeasurable hfin, ?_⟩
  rw [integral_toReal hF.aemeasurable (ae_lt_top hF hfin),
    lintegral_lintegral μ hf.ennreal_ofReal]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn)
    hf.aestronglyMeasurable).symm

private theorem pairing_second (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable f μ) (h2 : Integrable (fun x => f x ^ 2) μ) :
    Integrable (fun η : Measure ℝ => (∫ x, f x ∂η) ^ 2) (poissonPointProcess μ) ∧
      (∫ η, (∫ x, f x ∂η) ^ 2 ∂poissonPointProcess μ) =
        (∫ x, f x ∂μ) ^ 2 + ∫ x, f x ^ 2 ∂μ := by
  let F := fun η : Measure ℝ => (∫⁻ x, ENNReal.ofReal (f x) ∂η) ^ 2
  have hF : Measurable F := (Measure.measurable_lintegral hf.ennreal_ofReal).pow_const 2
  have hm : ∫⁻ η, F η ∂poissonPointProcess μ =
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ^ 2 + ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
    simpa only [← ENNReal.ofReal_pow (hn _)] using
      second_lintegral μ (fun x => ENNReal.ofReal (f x)) hf.ennreal_ofReal
  have hfin := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all _ hn)).2 hi
  have hfin2 := (lintegral_ofReal_ne_top_iff_integrable
    (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => sq_nonneg (f x))).2 h2
  have hfinF : ∫⁻ η, F η ∂poissonPointProcess μ ≠ ⊤ := by
    rw [hm]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top hfin, hfin2⟩
  have heq : (fun η : Measure ℝ => (∫ x, f x ∂η) ^ 2) = fun η => (F η).toReal := by
    funext η
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable]
    exact (ENNReal.toReal_pow _ _).symm
  rw [heq]
  refine ⟨integrable_toReal_of_lintegral_ne_top hF.aemeasurable hfinF, ?_⟩
  rw [integral_toReal hF.aemeasurable (ae_lt_top hF hfinF), hm,
    ENNReal.toReal_add (ENNReal.pow_ne_top hfin) hfin2, ENNReal.toReal_pow,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (f x))
      (hf.pow_const 2).aestronglyMeasurable]

private theorem reflected_integral (t T : ℝ) (f : ℝ → ℝ)
    (hi : IntegrableOn f (Icc 0 T)) :
    IntegrableOn (fun s => f (t - s)) (Icc (t - T) t) ∧
      (∫ s in Icc (t - T) t, f (t - s)) = ∫ u in Icc 0 T, f u := by
  have hpre : (fun s : ℝ => t - s) ⁻¹' Icc 0 T = Icc (t - T) t := by
    ext s
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hm := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
    (s := Icc 0 T) measurableSet_Icc
  rw [hpre] at hm
  exact ⟨(hm.integrable_comp hi.aestronglyMeasurable).2 hi,
    hm.integral_comp (measurableEmbedding_subLeft t) f⟩

/-- Independent carriers of real charge `q` arrive at rate `r > 0` as a Poisson point process
on `[t - T, t]` for real `t, T`. A measurable nonnegative impulse response `g` has positive finite
DC integral `G` and finite squared integral `G₂` on `[0, T]`. The filtered
output `X η = q * ∫ s, g (t - s) ∂η` is integrable and square-integrable, with mean `q * r * G`
and variance `q ^ 2 * r * G₂`. For unit DC gain, its mean is `Ibar = q * r` and its variance is
`2 * q * Ibar * B`, where `B = G₂ / (2 * G ^ 2)` is the equivalent noise bandwidth.

Integrability and square-integrability of the output are included explicitly to ensure that
the real-valued expectation and variance represent finite moments.

The MIT guide and Schottky's paper (and Last and Penrose: not read; unverified) assume
`q ≠ 0`, `T > 0`, and `g` vanishing outside `[0, T]`; the broader statement for arbitrary
real `q, T` and `g` without outside-`[0, T]` vanishing is derived here.

Sources: G. Last and M. Penrose, *Lectures on the Poisson Process* (21 August 2017),
Proposition 2.7, Theorem 4.1 and Eq. (4.26); MIT Department of Physics, *Johnson Noise and
Shot Noise* (Junior Lab guide, 2016–2017), Eq. (16); W. Schottky, *Über spontane
Stromschwankungen in verschiedenen Elektrizitätsleitern*, Annalen der Physik 362(23),
541–567 (1918), doi:10.1002/andp.19183622304. -/
public theorem schottky_shotNoise {q r t T : ℝ} (hr : 0 < r)
    (g : ℝ → ℝ) (hg : Measurable g) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_integrable : IntegrableOn g (Icc 0 T))
    (hg_sq_integrable : IntegrableOn (fun u => g u ^ 2) (Icc 0 T))
    (_hg_pos : 0 < ∫ u in Icc 0 T, g u) :
    let μ : Measure ℝ := r.toNNReal • (volume : Measure ℝ).restrict (Icc (t - T) t)
    let P := MathlibExt.Probability.PoissonPointProcess.poissonPointProcess μ
    let X : Measure ℝ → ℝ := fun η => q * ∫ s, g (t - s) ∂η
    let G : ℝ := ∫ u in Icc 0 T, g u
    let G₂ : ℝ := ∫ u in Icc 0 T, g u ^ 2
    let Ibar : ℝ := q * r
    let B : ℝ := G₂ / (2 * G ^ 2)
    Integrable X P ∧ MemLp X 2 P ∧
    (∫ η, X η ∂P) = q * r * G ∧
    variance X P = q ^ 2 * r * G₂ ∧
    (G = 1 → (∫ η, X η ∂P) = Ibar ∧ variance X P = 2 * q * Ibar * B)
    := by
  let μ : Measure ℝ := r.toNNReal • (volume : Measure ℝ).restrict (Icc (t - T) t)
  let P := poissonPointProcess μ
  let f : ℝ → ℝ := fun s => g (t - s)
  let Y : Measure ℝ → ℝ := fun η => ∫ s, f s ∂η
  let G : ℝ := ∫ u in Icc 0 T, g u
  let G₂ : ℝ := ∫ u in Icc 0 T, g u ^ 2
  change Integrable (fun η => q * Y η) P ∧ MemLp (fun η => q * Y η) 2 P ∧
    (∫ η, q * Y η ∂P) = q * r * G ∧
    variance (fun η => q * Y η) P = q ^ 2 * r * G₂ ∧
    (G = 1 → (∫ η, q * Y η ∂P) = q * r ∧
      variance (fun η => q * Y η) P = 2 * q * (q * r) * (G₂ / (2 * G ^ 2)))
  have hf : Measurable f := hg.comp (measurable_const.sub measurable_id)
  have hn : ∀ s, 0 ≤ f s := fun s => hg_nonneg (t - s)
  obtain ⟨hi, hG⟩ := reflected_integral t T g hg_integrable
  obtain ⟨hi2, hG₂⟩ := reflected_integral t T (fun u => g u ^ 2) hg_sq_integrable
  have hiμ : Integrable f μ := hi.smul_measure_nnreal
  have hi2μ : Integrable (fun s => f s ^ 2) μ := hi2.smul_measure_nnreal
  have hμG : (∫ s, f s ∂μ) = r * G := by
    rw [integral_smul_nnreal_measure, hG]
    simp only [NNReal.smul_def, Real.coe_toNNReal r hr.le, smul_eq_mul, G]
  have hμG₂ : (∫ s, f s ^ 2 ∂μ) = r * G₂ := by
    rw [integral_smul_nnreal_measure, hG₂]
    simp only [NNReal.smul_def, Real.coe_toNNReal r hr.le, smul_eq_mul, G₂]
  obtain ⟨hYi, hYmean⟩ := pairing_first μ f hf hn hiμ
  obtain ⟨hYsq, hYsecond⟩ := pairing_second μ f hf hn hiμ hi2μ
  have hYm : Measurable Y := by
    have heq : Y = fun η => (∫⁻ s, ENNReal.ofReal (f s) ∂η).toReal := by
      funext η
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable
    rw [heq]
    exact (Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal
  have hYlp : MemLp Y 2 P :=
    (memLp_two_iff_integrable_sq hYm.aestronglyMeasurable).2 hYsq
  have hmean : (∫ η, q * Y η ∂P) = q * r * G := by
    rw [integral_const_mul, hYmean, hμG]
    ring
  have hvar : variance (fun η => q * Y η) P = q ^ 2 * r * G₂ := by
    rw [variance_const_mul, variance_eq_sub hYlp]
    change q ^ 2 * ((∫ η, Y η ^ 2 ∂P) - (∫ η, Y η ∂P) ^ 2) = _
    rw [hYsecond, hYmean, hμG, hμG₂]
    ring
  refine ⟨hYi.const_mul q, hYlp.const_mul q, hmean, hvar, ?_⟩
  intro hunit
  constructor
  · simpa only [hunit, mul_one] using hmean
  · rw [hvar, hunit]
    ring

end MathlibExt.Physics
