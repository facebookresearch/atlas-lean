/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import CSLibExt.MachineLearning.PACLearning.RiskBridge
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Permutation-invariant learners and leave-one-out error

The expected leave-one-out error equals the expected population risk after training
on one fewer observation.

## Main definitions

- `IsPermutationInvariant`: a learner whose output is unchanged by permuting the sample.
- `leaveOneOutError`: the average zero-one loss testing each fit on its held-out observation.

## Main results

- `integral_leaveOneOutError_eq_integral_risk`: for any learner `A` and i.i.d.
  observations with law `D`, the expected leave-one-out error on `n + 1` observations is the
  expected population risk of the learner trained on `n` observations.

Source: I. Aden-Ali, Y. Cherapanamjeri, A. Shetty and N. Zhivotovskiy,
*Optimal PAC Bounds without Uniform Convergence*, FOCS (2023), arXiv:2304.09167,
Section 2.2, Assumptions 2.1 and 2.3. Remark 2.2, Eq. (1), gives the related upper bound
`M_{n+1}/(n+1)` on the expected risk, not this equality.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace CSLibExt.MachineLearning.GeneralizationBounds.LeaveOneOut

open Cslib.MachineLearning.PACLearning (zeroOneLoss)

/-- A learner `A` is permutation invariant if, for every sample size, every sample `S`, and every
permutation `π` of its indices, `A(S ∘ π) = A(S)`. -/
def IsPermutationInvariant {Z H : Type*} (A : ∀ m : ℕ, (Fin m → Z) → H) : Prop :=
  ∀ m S (π : Equiv.Perm (Fin m)), A m (S ∘ π) = A m S

/-- Average the zero-one losses, testing each fit on the observation deleted from its sample. -/
noncomputable def leaveOneOutError {X Y : Type*} {n : ℕ}
    (A : (Fin n → X × Y) → X → Y) (S : Fin (n + 1) → X × Y) : ℝ :=
  (1 / (n + 1 : ℕ) : ℝ) * ∑ i, zeroOneLoss (A (i.removeNth S)) (S i)

/-- The norm of the 0-1 loss is at most one. -/
private theorem norm_zeroOneLoss_le_one {X Y : Type*} (h : X → Y) (z : X × Y) :
    ‖zeroOneLoss h z‖ ≤ 1 := by
  classical
  simp only [zeroOneLoss, Set.indicator_apply]
  split <;> simp

/-- The fitted loss on the split sample is integrable against the product law. -/
private theorem integrable_splitLoss {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (A : ∀ m : ℕ, (Fin m → X × Y) → X → Y)
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (hmeas : Measurable fun p : (Fin n → X × Y) × (X × Y) =>
      zeroOneLoss (A n p.1) p.2) :
    Integrable (fun q : (X × Y) × (Fin n → X × Y) => zeroOneLoss (A n q.2) q.1)
      (D.prod (Measure.pi fun _ : Fin n => D)) :=
  Integrable.of_bound ((hmeas.comp measurable_swap).aestronglyMeasurable) 1
    (ae_of_all _ fun q => norm_zeroOneLoss_le_one (A n q.2) q.1)

/-- Each leave-one-out summand is integrable against the product law. -/
private theorem integrable_looSummand {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (A : ∀ m : ℕ, (Fin m → X × Y) → X → Y)
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (hmeas : Measurable fun p : (Fin n → X × Y) × (X × Y) =>
      zeroOneLoss (A n p.1) p.2) (i : Fin (n + 1)) :
    Integrable (fun S => zeroOneLoss (A n (i.removeNth S)) (S i))
      (Measure.pi fun _ : Fin (n + 1) => D) :=
  ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => D) i).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).mpr (integrable_splitLoss n A D hmeas)

/-- Each summand integrates to the expected risk: under i.i.d. sampling, splitting off coordinate
`i` identifies the joint law with the product of the training law and the test law. -/
private theorem integral_looSummand_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (A : ∀ m : ℕ, (Fin m → X × Y) → X → Y)
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (hmeas : Measurable fun p : (Fin n → X × Y) × (X × Y) =>
      zeroOneLoss (A n p.1) p.2) (i : Fin (n + 1)) :
    (∫ S, zeroOneLoss (A n (i.removeNth S)) (S i)
        ∂(Measure.pi fun _ : Fin (n + 1) => D))
      = ∫ T, risk zeroOneLoss D (A n T) ∂(Measure.pi fun _ : Fin n => D) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => D) i
  calc (∫ S, zeroOneLoss (A n (i.removeNth S)) (S i)
          ∂(Measure.pi fun _ : Fin (n + 1) => D))
        = ∫ S, (fun q : (X × Y) × (Fin n → X × Y) => zeroOneLoss (A n q.2) q.1)
            (MeasurableEquiv.piFinSuccAbove (fun _ => X × Y) i S)
            ∂(Measure.pi fun _ : Fin (n + 1) => D) := rfl
      _ = ∫ q, zeroOneLoss (A n q.2) q.1 ∂(D.prod (Measure.pi fun _ : Fin n => D)) :=
          MeasurePreserving.integral_comp' hmp
            (fun q : (X × Y) × (Fin n → X × Y) => zeroOneLoss (A n q.2) q.1)
      _ = ∫ T, ∫ z, zeroOneLoss (A n T) z ∂D ∂(Measure.pi fun _ : Fin n => D) :=
          integral_prod_symm _ (integrable_splitLoss n A D hmeas)
      _ = ∫ T, risk zeroOneLoss D (A n T) ∂(Measure.pi fun _ : Fin n => D) := rfl

/-- **Expected leave-one-out error.** For any learner `A` (permutation invariance is not needed)
and i.i.d.
labelled observations with law `D`, the expected leave-one-out error on `n + 1` observations
is the expected population risk of the learner trained on `n` observations.

Assume the fitted zero-one loss is jointly measurable in the training sample and test
observation.

Source: I. Aden-Ali, Y. Cherapanamjeri, A. Shetty and N. Zhivotovskiy,
*Optimal PAC Bounds without Uniform Convergence*, FOCS (2023), arXiv:2304.09167,
Section 2.2, Assumptions 2.1 and 2.3. Remark 2.2, Eq. (1), gives the related upper bound
`M_{n+1}/(n+1)` on the expected risk, not this equality.
The source assumes a permutation-invariant learner; the equality for any learner (using i.i.d.
product symmetry of the sample) is derived here. -/
public theorem integral_leaveOneOutError_eq_integral_risk {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ)
    (A : ∀ m : ℕ, (Fin m → X × Y) → X → Y)
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (hmeas : Measurable fun p : (Fin n → X × Y) × (X × Y) =>
      zeroOneLoss (A n p.1) p.2) :
    (∫ S, leaveOneOutError (A n) S ∂Measure.pi (fun _ : Fin (n + 1) => D)) =
      ∫ T, risk zeroOneLoss D (A n T) ∂Measure.pi (fun _ : Fin n => D) := by
  have hsum : (∫ S, ∑ i, zeroOneLoss (A n (i.removeNth S)) (S i)
      ∂(Measure.pi fun _ : Fin (n + 1) => D))
      = ∑ i, ∫ S, zeroOneLoss (A n (i.removeNth S)) (S i)
        ∂(Measure.pi fun _ : Fin (n + 1) => D) :=
    integral_finsetSum Finset.univ (fun i _ => integrable_looSummand n A D hmeas i)
  have hper : ∀ i : Fin (n + 1),
      (∫ S, zeroOneLoss (A n (i.removeNth S)) (S i)
        ∂(Measure.pi fun _ : Fin (n + 1) => D))
      = ∫ T, risk zeroOneLoss D (A n T) ∂(Measure.pi fun _ : Fin n => D) :=
    fun i => integral_looSummand_eq n A D hmeas i
  have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [leaveOneOutError, integral_const_mul, hsum, hper]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ hn0, one_mul]

end CSLibExt.MachineLearning.GeneralizationBounds.LeaveOneOut
