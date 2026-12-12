/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Normalizing the action of a kernel on a measure

A killed transition kernel acts linearly on measures but can lose mass. For finite positive
intermediate mass, normalizing after each step gives the same law as normalizing just once after
the composite transition.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- For a kernel `K` from `α` to `β` and a measure `μ` on `α`, divide `K ∘ₘ μ` by its
mass on the whole space. This is a probability law for finite, strictly positive mass;
Mathlib's conditional measure is zero for zero or infinite mass.

Sources: A. Velleret, arXiv:1912.00921v2, §§2.1–2.2 (conditional laws). -/
noncomputable def conditionedStep (K : Kernel α β) (μ : Measure α) : Measure β :=
  cond (K ∘ₘ μ) univ

/-- The normalized transition is a probability measure whenever the output mass of `K`
from `μ` is nonzero and finite.

Sources: A. Velleret, arXiv:1912.00921v2, §2.1; derived here for kernels. -/
theorem conditionedStep_isProbability (K : Kernel α β) (μ : Measure α)
    (h0 : (K ∘ₘ μ) univ ≠ 0) (hfin : (K ∘ₘ μ) univ ≠ ∞) :
    IsProbabilityMeasure (conditionedStep K μ) :=
  cond_isProbabilityMeasure_of_finite h0 hfin

/-- Multiplying the input measure of a kernel by a nonzero finite nonnegative scalar
leaves its normalized output unchanged, including in the zero-output case.

Sources: A. Velleret, arXiv:1912.00921v2, §2.1; derived here for kernels. -/
theorem conditionedStep_smul (K : Kernel α β) (μ : Measure α) {a : ℝ≥0∞}
    (h0 : a ≠ 0) (hfin : a ≠ ∞) : conditionedStep K (a • μ) = conditionedStep K μ := by
  simp only [conditionedStep, cond, Measure.restrict_univ, Measure.comp_smul,
    smul_apply, smul_eq_mul, smul_smul, ENNReal.mul_inv (.inl h0) (.inl hfin)]
  rw [mul_comm a⁻¹, ENNReal.inv_mul_cancel_right h0 hfin]

/-- If the intermediate mass is finite and nonzero, two successive normalized transitions
by `K` and `L` equal the normalized transition by the composite kernel `L ∘ₖ K`. In
particular this gives the semigroup law whenever the unnormalized kernels compose in time.

Sources: A. Velleret, arXiv:1912.00921v2, §2.2; derived here for kernels. -/
theorem conditionedStep_comp (K : Kernel α β) (L : Kernel β γ) (μ : Measure α)
    (h0 : (K ∘ₘ μ) univ ≠ 0) (hfin : (K ∘ₘ μ) univ ≠ ∞) :
    conditionedStep L (conditionedStep K μ) = conditionedStep (L ∘ₖ K) μ := by
  change conditionedStep L (cond (K ∘ₘ μ) univ) = _
  rw [cond, Measure.restrict_univ, conditionedStep_smul L _ (by simpa using hfin)
    (by simpa using h0)]
  simp only [conditionedStep, Measure.comp_assoc]

/-- For finite nonzero output mass, a measure is unchanged by the normalized transition
if and only if the unnormalized transition multiplies it by that mass.

Sources: A. Velleret, arXiv:1912.00921v2, §§2.1–2.2, eigenmeasure identity. -/
theorem conditionedStep_eq_self_iff (K : Kernel α α) (μ : Measure α)
    (h0 : (K ∘ₘ μ) univ ≠ 0) (hfin : (K ∘ₘ μ) univ ≠ ∞) :
    conditionedStep K μ = μ ↔ K ∘ₘ μ = ((K ∘ₘ μ) univ) • μ := by
  change cond (K ∘ₘ μ) univ = μ ↔ _
  rw [cond, Measure.restrict_univ]
  constructor
  · intro h
    calc
      _ = ((K ∘ₘ μ) univ) • (((K ∘ₘ μ) univ)⁻¹ • (K ∘ₘ μ)) := by
        rw [smul_smul, ENNReal.mul_inv_cancel h0 hfin, one_smul]
      _ = _ := congrArg _ h
  · intro h
    calc
      _ = ((K ∘ₘ μ) univ)⁻¹ • (((K ∘ₘ μ) univ) • μ) := congrArg _ h
      _ = μ := by rw [smul_smul, ENNReal.inv_mul_cancel h0 hfin, one_smul]

end ProbabilityTheory.Kernel

namespace ProbabilityTheory

open Real

/-- For a probability law `P` and a measurable nonpositive potential `U`, draw an independent
exponential clock of rate one. Conditional on that clock exceeding the threshold `-U(x)`, the
first marginal of the product measure is the exponential tilt `P.tilted U`.

Sources: A. Velleret, arXiv:1912.00921v2, §2.1 after Proposition 2.1.1;
proved here for a general measurable potential. -/
theorem tilted_eq_cond_exponential_clock {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (U : α → ℝ) (hU : Measurable U) (hneg : ∀ x, U x ≤ 0) :
    P.tilted U = (cond (P.prod (expMeasure 1)) {p : α × ℝ | -U p.1 < p.2}).map Prod.fst := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let E : Set (α × ℝ) := {p | -U p.1 < p.2}
  have hE : MeasurableSet E := measurableSet_lt (hU.comp measurable_fst).neg measurable_snd
  have tail (x : α) : expMeasure 1 (Ioi (-U x)) = ENNReal.ofReal (exp (U x)) := by
    rw [← ofReal_measureReal (μ := expMeasure 1) (s := Ioi (-U x))]
    congr 1
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      cdf_expMeasure_eq zero_lt_one, ite_eq_left (neg_nonneg.mpr (hneg x))]
    simp
  let g := fun x => ENNReal.ofReal (exp (U x))
  have hg : Measurable g := hU.exp.ennreal_ofReal
  have hm : ((P.prod (expMeasure 1)).restrict E).map Prod.fst = P.withDensity g := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
      Measure.prod_apply ((measurable_fst hs).inter hE), withDensity_apply _ hs,
      ← lintegral_indicator hs]
    apply lintegral_congr
    intro x
    by_cases h : x ∈ s
    · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ E) = Ioi (-U x) := by ext e; simp [E, h]
      rw [he, Set.indicator_of_mem h, tail]
    · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ E) = ∅ := by ext e; simp [E, h]
      rw [he, measure_empty, Set.indicator_of_notMem h]
  have hint : Integrable (fun x => exp (U x)) P := by
    apply Integrable.of_bound hU.exp.aestronglyMeasurable 1
    exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using hneg x
  have mass : P.prod (expMeasure 1) E = ENNReal.ofReal (∫ x, exp (U x) ∂P) := by
    have ht := congrArg (fun μ : Measure α => μ univ) hm
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ, withDensity_apply,
      g, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (exp_pos (U x)).le)]
      using ht
  change P.tilted U = (cond (P.prod (expMeasure 1)) E).map Prod.fst
  rw [cond, Measure.map_smul _ measurable_fst.aemeasurable, hm, mass, ← withDensity_smul _ hg,
    Measure.tilted]
  congr 1
  funext x
  change ENNReal.ofReal (exp (U x) / _) = _ * ENNReal.ofReal (exp (U x))
  rw [ENNReal.ofReal_div_of_pos (integral_exp_pos hint), div_eq_mul_inv, mul_comm]

end ProbabilityTheory
