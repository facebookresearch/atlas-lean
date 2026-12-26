/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mean-field representation of two-layer neural networks

`CSLibExt.MachineLearning.NeuralNetworks.meanFieldNetwork` defines the network integral.
`CSLibExt.MachineLearning.NeuralNetworks.IsMeanFieldRepresentation` records its probability
measure representation. `CSLibExt.MachineLearning.NeuralNetworks.meanFieldFeatureMoment` is the
extended nonnegative feature second moment at a parameter, and
`CSLibExt.MachineLearning.NeuralNetworks.IsMeanFieldAdmissible` selects the probability parameter
measures whose integrated feature second moment is finite.
`CSLibExt.MachineLearning.NeuralNetworks.meanFieldPotential`,
`CSLibExt.MachineLearning.NeuralNetworks.meanFieldInteraction`, and
`CSLibExt.MachineLearning.NeuralNetworks.meanFieldRisk` define the squared-loss risk terms.

## Main results

`CSLibExt.MachineLearning.NeuralNetworks.meanField_representation` proves interaction symmetry,
finite-moment integrability, the network representation and risk decomposition, and admissibility
and convexity along probability-measure mixtures. The proof uses product-measure integrability
and Fubini's theorem.

Sources: S. Mei, A. Montanari and P.-M. Nguyen, *A mean field view of the landscape of two-layer
neural networks*, PNAS 115(33) (2018), E7665–E7671, §2,
https://doi.org/10.1073/pnas.1806579115; L. Chizat and F. Bach, *On the global convergence of
gradient descent for over-parameterized models using optimal transport*, NeurIPS 31 (2018), §2,
https://proceedings.neurips.cc/paper/2018/hash/a1afc58c6ca9540d057299ec3016d726-Abstract.html.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CSLibExt.MachineLearning.NeuralNetworks

/-- For a parameter measure `μ`, `f_μ(x) = ∫ Φ(θ, x) dμ(θ)`, the real Bochner integral (zero if
the section is not integrable). -/
noncomputable def meanFieldNetwork {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (μ : Measure Θ) (x : X) : ℝ :=
  ∫ θ, Φ (θ, x) ∂μ

/-- A probability measure `μ` represents `f` under an input measure `ρ` if, for `ρ`-almost every
`x`, `Φ(·, x)` is `μ`-integrable and `f(x) = ∫ Φ(θ, x) dμ(θ)`. -/
def IsMeanFieldRepresentation {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (ρ : Measure X) (f : X → ℝ) (μ : Measure Θ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ x ∂ρ,
    Integrable (fun θ ↦ Φ (θ, x)) μ ∧ f x = ∫ θ, Φ (θ, x) ∂μ

/-- For a data measure `D`, the feature second moment at `θ` is the extended nonnegative integral
`M_D(θ) = ∫ |Φ(θ, x)|² dD(x, y)`. -/
noncomputable def meanFieldFeatureMoment {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ z, ‖Φ (θ, z.1)‖ₑ ^ 2 ∂D

/-- Probability parameter measures with finite integrated feature second moment. -/
def IsMeanFieldAdmissible {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (μ : Measure Θ) : Prop :=
  IsProbabilityMeasure μ ∧ (∫⁻ θ, meanFieldFeatureMoment Φ D θ ∂μ) < ∞

/-- For a data measure `D`, the linear potential is `V(θ) = -∫ y Φ(θ, x) dD(x, y)`, the real
Bochner integral against `D` (zero if the integrand is not integrable). -/
noncomputable def meanFieldPotential {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (θ : Θ) : ℝ :=
  -(∫ z, z.2 * Φ (θ, z.1) ∂D)

/-- For a data measure `D`, the interaction kernel is `U(θ, θ') = ∫ Φ(θ, x) Φ(θ', x) dD(x, y)`,
the real Bochner integral against `D` (zero if the integrand is not integrable). -/
noncomputable def meanFieldInteraction {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (θ θ' : Θ) : ℝ :=
  ∫ z, Φ (θ, z.1) * Φ (θ', z.1) ∂D

/-- For a data measure `D` and parameter measure `μ`, the risk is
`R_D(μ) = ½ ∫ (f_μ(x) - y)² dD(x, y)`, with value zero if the squared residual is not
integrable. -/
noncomputable def meanFieldRisk {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (μ : Measure Θ) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, (meanFieldNetwork Φ μ z.1 - z.2) ^ 2 ∂D

private lemma memLp_of_secondMoment {A : Type*} [MeasurableSpace A]
    (m : Measure A) (f : A → ℝ) (hf : Measurable f)
    (hm : (∫⁻ a, ‖f a‖ₑ ^ 2 ∂m) < ∞) : MemLp f 2 m := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ENNReal) ≠ 0)]
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num) (by simp) hf.aestronglyMeasurable).mpr
  simpa using hm

private lemma feature_measurable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (hΦ : Measurable Φ) (θ : Θ) :
    Measurable (fun z : X × ℝ ↦ Φ (θ, z.1)) := by
  exact hΦ.comp (measurable_const.prodMk measurable_fst)

private lemma feature_memLp {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (hΦ : Measurable Φ) (D : Measure (X × ℝ))
    (θ : Θ) (hθ : meanFieldFeatureMoment Φ D θ < ∞) :
    MemLp (fun z : X × ℝ ↦ Φ (θ, z.1)) 2 D := by
  exact memLp_of_secondMoment D _ (feature_measurable Φ hΦ θ) hθ

private lemma joint_memLp {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (hΦ : Measurable Φ) (D : Measure (X × ℝ))
    [IsProbabilityMeasure D] (μ : Measure Θ) (hμ : IsMeanFieldAdmissible Φ D μ) :
    MemLp (fun p : Θ × (X × ℝ) ↦ Φ (p.1, p.2.1)) 2 (μ.prod D) := by
  apply memLp_of_secondMoment
  · exact hΦ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  · rw [lintegral_prod _ (by fun_prop)]
    exact hμ.2

private lemma triple_integrable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (hΦ : Measurable Φ) (D : Measure (X × ℝ))
    [IsProbabilityMeasure D] (μ : Measure Θ) (hμ : IsMeanFieldAdmissible Φ D μ) :
    Integrable (fun p : (Θ × Θ) × (X × ℝ) ↦
      Φ (p.1.1, p.2.1) * Φ (p.1.2, p.2.1)) ((μ.prod μ).prod D) := by
  let : IsProbabilityMeasure μ := hμ.1
  have h := joint_memLp Φ hΦ D μ hμ
  have h₂ : MemLp (fun p : (Θ × Θ) × (X × ℝ) ↦ Φ (p.1.2, p.2.1)) 2
      ((μ.prod μ).prod D) :=
    (h.comp_snd μ).comp_measurePreserving (measurePreserving_prodAssoc μ μ D)
  have h₁ : MemLp (fun p : (Θ × Θ) × (X × ℝ) ↦ Φ (p.1.1, p.2.1)) 2
      ((μ.prod μ).prod D) :=
    h₂.comp_measurePreserving
      ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id D))
  exact h₁.integrable_mul h₂

private lemma admissible_consequences {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (hΦ : Measurable Φ) (D : Measure (X × ℝ))
    [IsProbabilityMeasure D] (hLabel : (∫⁻ z, ‖z.2‖ₑ ^ 2 ∂D) < ∞)
    (μ : Measure Θ) (hμ : IsMeanFieldAdmissible Φ D μ) :
    IsMeanFieldRepresentation Φ (D.map Prod.fst) (meanFieldNetwork Φ μ) μ ∧
    Integrable (fun z ↦ (meanFieldNetwork Φ μ z.1 - z.2) ^ 2) D ∧
    Integrable (meanFieldPotential Φ D) μ ∧
    Integrable (fun p : Θ × Θ ↦ meanFieldInteraction Φ D p.1 p.2) (μ.prod μ) ∧
    Integrable (fun θ ↦ ∫ θ', meanFieldInteraction Φ D θ θ' ∂μ) μ ∧
    meanFieldRisk Φ D μ =
      (1 / 2 : ℝ) * (∫ z, z.2 ^ 2 ∂D) + (∫ θ, meanFieldPotential Φ D θ ∂μ) +
        (1 / 2 : ℝ) * ∫ θ, ∫ θ', meanFieldInteraction Φ D θ θ' ∂μ ∂μ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hj := joint_memLp Φ hΦ D μ hμ
  have hy := memLp_of_secondMoment D (fun z : X × ℝ ↦ z.2) measurable_snd hLabel
  have hc : Integrable (fun p : Θ × (X × ℝ) ↦ p.2.2 * Φ (p.1, p.2.1))
      (μ.prod D) := (hy.comp_snd μ).integrable_mul hj
  have ht := triple_integrable Φ hΦ D μ hμ
  have hU : Integrable (fun p : Θ × Θ ↦ meanFieldInteraction Φ D p.1 p.2)
      (μ.prod μ) := ht.integral_prod_left
  have hfsq : Integrable (fun z : X × ℝ ↦ (meanFieldNetwork Φ μ z.1) ^ 2) D := by
    have hi := ht.integral_prod_right
    convert hi using 1
    ext z
    rw [integral_prod_mul (fun θ ↦ Φ (θ, z.1)) (fun θ ↦ Φ (θ, z.1))]
    simp only [meanFieldNetwork, pow_two]
  have hm : AEStronglyMeasurable (fun z : X × ℝ ↦ meanFieldNetwork Φ μ z.1) D :=
    (hj.integrable (by norm_num)).integral_prod_right.aestronglyMeasurable
  have hf : MemLp (fun z : X × ℝ ↦ meanFieldNetwork Φ μ z.1) 2 D :=
    (memLp_two_iff_integrable_sq hm).mpr hfsq
  have hres := (hf.sub hy).integrable_sq
  have hV : Integrable (meanFieldPotential Φ D) μ := hc.integral_prod_left.neg
  have hinner : Integrable (fun θ ↦ ∫ θ', meanFieldInteraction Φ D θ θ' ∂μ) μ :=
    hU.integral_prod_left
  refine ⟨?_, hres, hV, hU, hinner, ?_⟩
  · refine ⟨hμ.1, ?_⟩
    have hi : MemLp Φ 2 (μ.prod (D.map Prod.fst)) := by
      apply memLp_of_secondMoment _ Φ hΦ
      rw [lintegral_prod _ (by fun_prop)]
      calc
        _ = ∫⁻ θ, ∫⁻ z : X × ℝ, ‖Φ (θ, z.1)‖ₑ ^ 2 ∂D ∂μ := by
          apply lintegral_congr
          intro θ
          exact lintegral_map (by fun_prop) measurable_fst
        _ < ∞ := hμ.2
    filter_upwards [(hi.integrable (by norm_num)).prod_left_ae] with x hx
    exact ⟨hx, rfl⟩
  · have hcross : Integrable (fun z : X × ℝ ↦ z.2 * meanFieldNetwork Φ μ z.1) D :=
      hy.integrable_mul hf
    have hsub : Integrable (fun z : X × ℝ ↦ z.2 ^ 2 -
        2 * (z.2 * meanFieldNetwork Φ μ z.1)) D :=
      hy.integrable_sq.sub (hcross.const_mul 2)
    have he : (∫ z, (meanFieldNetwork Φ μ z.1 - z.2) ^ 2 ∂D) =
        (∫ z, z.2 ^ 2 ∂D) - 2 * (∫ z, z.2 * meanFieldNetwork Φ μ z.1 ∂D) +
          (∫ z, meanFieldNetwork Φ μ z.1 ^ 2 ∂D) := by
      calc
        _ = ∫ z, z.2 ^ 2 - 2 * (z.2 * meanFieldNetwork Φ μ z.1) +
            meanFieldNetwork Φ μ z.1 ^ 2 ∂D := by congr 1; ext z; ring
        _ = _ := by
          rw [integral_add hsub hfsq]
          congr 1
          rw [integral_sub hy.integrable_sq (hcross.const_mul 2), integral_const_mul]
    have hv : (∫ θ, meanFieldPotential Φ D θ ∂μ) =
        -(∫ z, z.2 * meanFieldNetwork Φ μ z.1 ∂D) := by
      simp only [meanFieldPotential, integral_neg]
      rw [integral_integral_swap hc]
      simp only [meanFieldNetwork, integral_const_mul]
    have hu : (∫ θ, ∫ θ', meanFieldInteraction Φ D θ θ' ∂μ ∂μ) =
        ∫ z, meanFieldNetwork Φ μ z.1 ^ 2 ∂D := by
      rw [integral_integral hU]
      change (∫ p, ∫ z, Φ (p.1, z.1) * Φ (p.2, z.1) ∂D ∂μ.prod μ) = _
      rw [integral_integral_swap ht]
      apply integral_congr_ae
      filter_upwards with z
      simpa only [meanFieldNetwork, pow_two] using
        integral_prod_mul (μ := μ) (ν := μ) (fun θ ↦ Φ (θ, z.1)) (fun θ ↦ Φ (θ, z.1))
    rw [meanFieldRisk, he, hv, hu]
    ring

private lemma mixture_admissible {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (D : Measure (X × ℝ)) (μ ν : Measure Θ)
    (hμ : IsMeanFieldAdmissible Φ D μ) (hν : IsMeanFieldAdmissible Φ D ν)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    IsMeanFieldAdmissible Φ D (ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
    simp
  · rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.2,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2⟩

private lemma mixture_convex {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (hΦ : Measurable Φ) (D : Measure (X × ℝ))
    [IsProbabilityMeasure D] (hLabel : (∫⁻ z, ‖z.2‖ₑ ^ 2 ∂D) < ∞)
    (μ ν : Measure Θ) (hμ : IsMeanFieldAdmissible Φ D μ)
    (hν : IsMeanFieldAdmissible Φ D ν) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    meanFieldRisk Φ D (ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) ≤
      t * meanFieldRisk Φ D μ + (1 - t) * meanFieldRisk Φ D ν := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  let ξ := ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν
  have hξ := mixture_admissible Φ D μ ν hμ hν t ht
  have hiμ := (admissible_consequences Φ hΦ D hLabel μ hμ).2.1
  have hiν := (admissible_consequences Φ hΦ D hLabel ν hν).2.1
  have hiξ := (admissible_consequences Φ hΦ D hLabel ξ hξ).2.1
  have hl : ∀ᵐ z : X × ℝ ∂D, meanFieldNetwork Φ ξ z.1 =
      t * meanFieldNetwork Φ μ z.1 + (1 - t) * meanFieldNetwork Φ ν z.1 := by
    filter_upwards [(joint_memLp Φ hΦ D μ hμ).integrable (by norm_num) |>.prod_left_ae,
      (joint_memLp Φ hΦ D ν hν).integrable (by norm_num) |>.prod_left_ae] with z hzμ hzν
    dsimp only [meanFieldNetwork, ξ]
    rw [integral_add_measure (hzμ.smul_measure (by simp)) (hzν.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.toReal_ofReal ht.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), smul_eq_mul]
  have he : (∫ z, (meanFieldNetwork Φ ξ z.1 - z.2) ^ 2 ∂D) ≤
      t * (∫ z, (meanFieldNetwork Φ μ z.1 - z.2) ^ 2 ∂D) +
        (1 - t) * (∫ z, (meanFieldNetwork Φ ν z.1 - z.2) ^ 2 ∂D) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiμ.const_mul t) (hiν.const_mul (1 - t))]
    apply integral_mono_ae hiξ ((hiμ.const_mul t).add (hiν.const_mul (1 - t)))
    filter_upwards [hl] with z hz
    rw [hz]
    dsimp only [Pi.add_apply]
    have hp := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
      (sq_nonneg (meanFieldNetwork Φ μ z.1 - meanFieldNetwork Φ ν z.1))
    nlinarith
  dsimp only [meanFieldRisk]
  nlinarith

/-- **Mean-field risk of two-layer networks.** Let the neuron feature `Φ` be jointly measurable
and let `D` be a probability measure on inputs and labels with finite label second moment. Then
the interaction kernel is symmetric; `y Φ(θ, x)` is `D`-integrable whenever the feature second
moment at `θ` is finite; and `Φ(θ, x) Φ(θ', x)` is `D`-integrable whenever the feature second
moments at both `θ` and `θ'` are finite. For every probability parameter measure `μ` with finite
integrated feature second moment, `μ` represents its mean-field network under the input
marginal; the squared residual, the potential, the interaction kernel on `μ ⊗ μ` and its inner
integral are integrable; and the risk is
`½ ∫ y² dD + ∫ V dμ + ½ ∫∫ U(θ, θ') dμ(θ') dμ(θ)`. The set of such measures is closed under
mixtures `t μ + (1 - t) ν` with `t ∈ [0, 1]`, and the risk is convex along them.

The abstract measurable parameter space includes measurable subsets of Euclidean space.
Joint measurability supplies the measurability required for integration and Fubini; the extended
nonnegative moments encode genuine finiteness.

Chizat and Bach supply the particle formulation in a Euclidean parameter domain. The arbitrary
measurable-space formulation and the explicit finite-moment hypotheses below are the formulation
used here.

Sources: S. Mei, A. Montanari and P.-M. Nguyen, *A mean field view of the landscape of two-layer
neural networks*, PNAS 115(33) (2018), E7665–E7671, §2,
https://doi.org/10.1073/pnas.1806579115; L. Chizat and F. Bach, *On the global convergence of
gradient descent for over-parameterized models using optimal transport*, NeurIPS 31 (2018), §2,
https://proceedings.neurips.cc/paper/2018/hash/a1afc58c6ca9540d057299ec3016d726-Abstract.html. -/
public theorem meanField_representation {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (Φ : Θ × X → ℝ) (hΦ : Measurable Φ) :
    (∀ (D : Measure (X × ℝ)) (hD : IsProbabilityMeasure D)
      (hLabel : (∫⁻ z, ‖z.2‖ₑ ^ 2 ∂D) < ∞),
      (∀ θ θ' : Θ, meanFieldInteraction Φ D θ θ' = meanFieldInteraction Φ D θ' θ) ∧
      (∀ θ : Θ, meanFieldFeatureMoment Φ D θ < ∞ →
        Integrable (fun z ↦ z.2 * Φ (θ, z.1)) D) ∧
      (∀ θ θ' : Θ, meanFieldFeatureMoment Φ D θ < ∞ →
        meanFieldFeatureMoment Φ D θ' < ∞ →
        Integrable (fun z ↦ Φ (θ, z.1) * Φ (θ', z.1)) D) ∧
      (∀ (μ : Measure Θ) (hμ : IsMeanFieldAdmissible Φ D μ),
        IsMeanFieldRepresentation Φ (D.map Prod.fst) (meanFieldNetwork Φ μ) μ ∧
        Integrable (fun z ↦ (meanFieldNetwork Φ μ z.1 - z.2) ^ 2) D ∧
        Integrable (meanFieldPotential Φ D) μ ∧
        Integrable (fun p : Θ × Θ ↦ meanFieldInteraction Φ D p.1 p.2) (μ.prod μ) ∧
        Integrable (fun θ ↦ ∫ θ', meanFieldInteraction Φ D θ θ' ∂μ) μ ∧
        meanFieldRisk Φ D μ =
          (1 / 2 : ℝ) * (∫ z, z.2 ^ 2 ∂D) + (∫ θ, meanFieldPotential Φ D θ ∂μ) +
            (1 / 2 : ℝ) * ∫ θ, ∫ θ', meanFieldInteraction Φ D θ θ' ∂μ ∂μ) ∧
      (∀ (μ ν : Measure Θ) (hμ : IsMeanFieldAdmissible Φ D μ)
        (hν : IsMeanFieldAdmissible Φ D ν) (t : ℝ) (ht : t ∈ Set.Icc 0 1),
        IsMeanFieldAdmissible Φ D (ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) ∧
        meanFieldRisk Φ D (ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) ≤
          t * meanFieldRisk Φ D μ + (1 - t) * meanFieldRisk Φ D ν))
    := by
  intro D hD hLabel
  let : IsProbabilityMeasure D := hD
  have hy := memLp_of_secondMoment D (fun z : X × ℝ ↦ z.2) measurable_snd hLabel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ θ'
    unfold meanFieldInteraction
    congr 1
    ext z
    exact mul_comm _ _
  · intro θ hθ
    exact hy.integrable_mul (feature_memLp Φ hΦ D θ hθ)
  · intro θ θ' hθ hθ'
    exact (feature_memLp Φ hΦ D θ hθ).integrable_mul (feature_memLp Φ hΦ D θ' hθ')
  · intro μ hμ
    exact admissible_consequences Φ hΦ D hLabel μ hμ
  · intro μ ν hμ hν t ht
    exact ⟨mixture_admissible Φ D μ ν hμ hν t ht,
      mixture_convex Φ hΦ D hLabel μ ν hμ hν t ht⟩

end CSLibExt.MachineLearning.NeuralNetworks
