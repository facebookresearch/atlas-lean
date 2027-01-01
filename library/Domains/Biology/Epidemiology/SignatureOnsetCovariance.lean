/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SignatureMixtureDiseaseHazard
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Independence.Basic

/-!
# Dependence between first onsets in the signature mixture

Conditionally on both latent arrays, the first-onset law is a product across diseases.
Mixing the law makes the conditional probabilities random variables on a common space.
-/

namespace Domains.Biology.Epidemiology.SignatureMixtureDiseaseHazard

open MeasureTheory ProbabilityTheory

/-- **Covariance of first-onset events in a signature mixture.** Fix an individual `i`,
two distinct diseases `d` and `e`, and any sets `A` and `B` of first-onset indices, including
the possibility of no onset (index `T`). On any probability space, let `z` give realized
calibrated pairs of loading logits and signature–disease logits for parameters `p`.
The conditional event probabilities `a` and `b` use the model's softmax signature weights
and disease logits. Assume both probabilities are almost everywhere strongly measurable.

Define mixed event probabilities by averaging their conditional probabilities. The mixed
joint probability minus the product of the mixed marginal probabilities is exactly the
covariance of `a` and `b`. Thus all dependence between these events comes through the
signature-dependent probabilities. The identity holds for every joint law of the latent
arrays and includes the case of zero variance. -/
public theorem mixedOnset_covariance {N D K T P : ℕ} (p : Parameters N D K T P)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Ω → CalibratedLatents N D K T p.calibration) (i : Fin N)
    (d e : Fin D) (hne : d ≠ e) (A B : Set (Fin (T + 1))) :
    let ν := fun ω =>
      ((signatureMixtureDiseaseHazardWithGaussianProcessLoadings p).conditionalOnsets (z ω) i :
        Measure (Fin D → Fin (T + 1)))
    let a := fun ω => (diseaseOnsetLaw (hazard (z ω) i d) : Measure (Fin (T + 1))).real A
    let b := fun ω => (diseaseOnsetLaw (hazard (z ω) i e) : Measure (Fin (T + 1))).real B
    AEStronglyMeasurable a μ → AEStronglyMeasurable b μ →
      (∫ ω, (ν ω).real {u | u d ∈ A ∧ u e ∈ B} ∂μ) -
        (∫ ω, a ω ∂μ) * (∫ ω, b ω ∂μ) = covariance a b μ := by
  intro ν a b ha hb
  have ha₂ : MemLp a 2 μ := MemLp.of_bound ha 1 <| Filter.Eventually.of_forall fun ω => by
    unfold a
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hb₂ : MemLp b 2 μ := MemLp.of_bound hb 1 <| Filter.Eventually.of_forall fun ω => by
    unfold b
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [covariance_eq_sub ha₂ hb₂]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  let m := fun j : Fin D => (diseaseOnsetLaw (hazard (z ω) i j) : Measure (Fin (T + 1)))
  have hi : iIndepFun (fun j (u : Fin D → Fin (T + 1)) => u j) (Measure.pi m) :=
    iIndepFun_pi (μ := m) (X := fun _ => id) fun _ => aemeasurable_id
  have h := indepFun_iff_measure_inter_preimage_eq_mul.mp (hi.indepFun hne)
    A B MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hm (j : Fin D) (S : Set (Fin (T + 1))) :
      (Measure.pi m).real {u | u j ∈ S} = (m j).real S :=
    (measurePreserving_eval m j).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet
  change (Measure.pi m).real {u | u d ∈ A ∧ u e ∈ B} = (m d).real A * (m e).real B
  rw [← hm d A, ← hm e B]
  exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul

end Domains.Biology.Epidemiology.SignatureMixtureDiseaseHazard
