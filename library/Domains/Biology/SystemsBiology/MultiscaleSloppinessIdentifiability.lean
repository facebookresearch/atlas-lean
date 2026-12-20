/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import MathlibExt.Topology.Semicontinuity.StrictLowerBound
import MathlibExt.InformationTheory.ScalarGaussianKL

/-!
# Multiscale sloppiness and identifiability of model predictions

The denominator of the sloppiness ratio tests whether a parameter is isolated *by its
observation law*. To test identifiability of its noise-free prediction instead, the noise
mechanism must distinguish that prediction from all other realized predictions. No such
assumption is needed in the direction from positive denominators to identifiability.
-/

@[expose] public section

open InformationTheory MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SystemsBiology.MultiscaleSloppiness

/-- For a metric parameter space `P`, observation laws `μ` on a measurable space, base point
`p₀` and real radius `δ`, the sloppiness denominator is the infimum of `KL(μ p ‖ μ p₀)` over
`dist p p₀ = δ`. It is taken in the extended nonnegative reals, so an empty sphere gives `∞`.

Sources: Dufresne, Harrington and Raman, *The geometry of sloppiness*, equation (4) and
Definition 4.11, https://doi.org/10.18409/jas.v9i1.64. -/
noncomputable def sloppinessDenominator {P Ω : Type*} [MetricSpace P] [MeasurableSpace Ω]
    (μ : P → Measure Ω) (p₀ : P) (δ : ℝ) : ℝ≥0∞ :=
  sInf ((fun p => klDiv (μ p) (μ p₀)) '' sphere p₀ δ)

/-- For a prediction map `φ` on a metric parameter space and probability laws `law` indexed by
predictions, if the KL sloppiness denominator at `p₀` is positive at every positive radius,
then the prediction fiber of `p₀` is its singleton. No compactness, semicontinuity, or
separation assumption is needed.

Sources: Dufresne, Harrington and Raman, *The geometry of sloppiness*, Theorem 4.13,
reverse implication, https://doi.org/10.18409/jas.v9i1.64. -/
theorem fiber_eq_singleton_of_pos_denominator {P Y Ω : Type*} [MetricSpace P] [MeasurableSpace Ω]
    (φ : P → Y) (law : Y → Measure Ω) [∀ y, IsProbabilityMeasure (law y)] (p₀ : P)
    (hpos : ∀ δ > 0, 0 < sloppinessDenominator (law ∘ φ) p₀ δ) :
    φ ⁻¹' {φ p₀} = {p₀} := by
  ext p
  change (φ p = φ p₀) ↔ p = p₀
  refine ⟨fun hp => ?_, congrArg φ⟩
  by_contra hne
  have h := hpos (dist p p₀) (dist_pos.mpr hne)
  have hle : sloppinessDenominator (law ∘ φ) p₀ (dist p p₀) ≤ klDiv (law (φ p)) (law (φ p₀)) :=
    sInf_le ⟨p, rfl, rfl⟩
  rw [hp, klDiv_self] at hle
  exact h.not_ge hle

/-- Fix a prediction map `φ` on a metric parameter space, probability laws `law` indexed by
predictions, and a base point `p₀`. Suppose every positive-radius reference sphere about `p₀`
is compact, the KL divergence to the law at `p₀` is lower semicontinuous, and every parameter
with the same observation law as `p₀` has its prediction. Then the prediction fiber of `p₀`
is its singleton exactly when the sloppiness denominator is strictly positive at every positive
radius, including empty spheres (infimum `∞`). The conclusion concerns the denominator, not
finiteness of the ratio.

Sources: Dufresne, Harrington and Raman, *The geometry of sloppiness*, Theorem 4.13 and the
paragraph after equation (4), https://doi.org/10.18409/jas.v9i1.64. The separation and
minimum-attainment conditions used in the proof are explicit here. -/
theorem fiber_eq_singleton_iff_pos_denominator {P Y Ω : Type*} [MetricSpace P] [MeasurableSpace Ω]
    (φ : P → Y) (law : Y → Measure Ω) [∀ y, IsProbabilityMeasure (law y)] (p₀ : P)
    (hcompact : ∀ δ > 0, IsCompact (sphere p₀ δ))
    (hlsc : LowerSemicontinuous fun p => klDiv (law (φ p)) (law (φ p₀)))
    (hsep : ∀ p, law (φ p) = law (φ p₀) → φ p = φ p₀) :
    φ ⁻¹' {φ p₀} = {p₀} ↔ ∀ δ > 0, 0 < sloppinessDenominator (law ∘ φ) p₀ δ := by
  refine ⟨fun h δ hδ => ?_, fiber_eq_singleton_of_pos_denominator φ law p₀⟩
  apply ((hcompact δ hδ).lt_sInf_image_iff_of_lowerSemicontinuousOn
    (hlsc.lowerSemicontinuousOn _) ENNReal.zero_lt_top).2
  intro p hp
  apply pos_iff_ne_zero.mpr
  intro hz
  have hmem : p ∈ φ ⁻¹' {φ p₀} := hsep p (klDiv_eq_zero_iff.mp hz)
  rw [h] at hmem
  exact ne_of_mem_sphere hp hδ.ne' hmem

/-- Let a closed subset `s` of finite-dimensional real Euclidean space parametrize the reference
metric space `P` by a bijection `e` that is both Lipschitz and antilipschitz. For a prediction
map `φ`, probability laws indexed by its predictions, and base parameter `p₀`, suppose the KL
divergence to the base law is lower semicontinuous and equality with the base law forces equality
with the base prediction. The prediction fiber is a singleton if and only if the infimum of KL
divergence on every positive-radius reference sphere is positive (empty infimum `∞`).

Sources: Dufresne, Harrington and Raman, *The geometry of sloppiness*, Theorem 4.13,
https://doi.org/10.18409/jas.v9i1.64; closedness, semicontinuity and separation are made
explicit in this version. -/
theorem fiber_eq_singleton_iff_of_closed_euclidean {r : ℕ} {P Y Ω : Type*} [MetricSpace P]
    [MeasurableSpace Ω] {s : Set (EuclideanSpace ℝ (Fin r))} (hs : IsClosed s) (e : s ≃ P)
    {C K : ℝ≥0} (hlip : LipschitzWith C e) (hanti : AntilipschitzWith K e)
    (φ : P → Y) (law : Y → Measure Ω) [∀ y, IsProbabilityMeasure (law y)] (p₀ : P)
    (hlsc : LowerSemicontinuous fun p => klDiv (law (φ p)) (law (φ p₀)))
    (hsep : ∀ p, law (φ p) = law (φ p₀) → φ p = φ p₀) :
    φ ⁻¹' {φ p₀} = {p₀} ↔ ∀ δ > 0, 0 < sloppinessDenominator (law ∘ φ) p₀ δ := by
  let : ProperSpace s := ProperSpace.of_isClosed hs
  let : ProperSpace P := hanti.properSpace hlip.continuous e.surjective
  exact fiber_eq_singleton_iff_pos_denominator φ law p₀ (fun δ _ => isCompact_sphere _ δ) hlsc hsep

/-- **Squared-mean Gaussian counterexample.** On the real line with its Euclidean metric and
identity prediction, let the observation law at `p` be `N(p², 1)`. The prediction fiber at `1`
is `{1}`. Its KL profile is `ofReal ((p² - 1)² / 2)` and is continuous. Nevertheless the
infimum on the sphere of radius `2` about `1` is zero: `-1` gives the same observation law.

Sources: Counterexample derived here to the unconditioned characterization in Dufresne,
Harrington and Raman, *The geometry of sloppiness*, Theorem 4.13; compare the Gaussian
formula in Example 4.1, https://doi.org/10.18409/jas.v9i1.64. -/
theorem squaredMeanGaussian_counterexample :
    let μ := fun p : ℝ => gaussianReal (p ^ 2) 1
    (id : ℝ → ℝ) ⁻¹' {1} = {1} ∧
      (∀ p, klDiv (μ p) (μ 1) = ENNReal.ofReal ((p ^ 2 - 1) ^ 2 / 2)) ∧
      Continuous (fun p => klDiv (μ p) (μ 1)) ∧ sloppinessDenominator μ 1 2 = 0 := by
  dsimp only
  have hformula (p : ℝ) : klDiv (gaussianReal (p ^ 2) 1) (gaussianReal ((1 : ℝ) ^ 2) 1) =
      ENNReal.ofReal ((p ^ 2 - 1) ^ 2 / 2) := by
    rw [MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal_same_variance
      (p ^ 2) ((1 : ℝ) ^ 2) (1 : ℝ≥0) zero_lt_one]
    simp only [one_pow, NNReal.coe_one, mul_one]
  refine ⟨rfl, hformula, ?_, le_antisymm ?_ bot_le⟩
  · simp only [hformula]
    exact ENNReal.continuous_ofReal.comp
      (((continuous_id.pow 2).sub continuous_const).pow 2 |>.div_const 2)
  · have hmem : (-1 : ℝ) ∈ sphere (1 : ℝ) 2 := by norm_num [mem_sphere, Real.dist_eq]
    have hle : sloppinessDenominator (fun p : ℝ => gaussianReal (p ^ 2) 1) 1 2 ≤
        klDiv (gaussianReal ((-1 : ℝ) ^ 2) 1) (gaussianReal ((1 : ℝ) ^ 2) 1) :=
      sInf_le ⟨-1, hmem, rfl⟩
    apply hle.trans_eq
    rw [hformula]
    norm_num

end SystemsBiology.MultiscaleSloppiness
