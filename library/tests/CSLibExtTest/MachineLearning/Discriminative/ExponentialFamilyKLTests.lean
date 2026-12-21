/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Discriminative.ExponentialFamilyKL

/-! # Tests for `ExponentialFamilyKL`

* The divergence from a law to itself is zero.
* For the Bernoulli family (logistic regression), with log-partition function the softplus and
  mean the logistic function, the divergence is
  `softplus η' - softplus η - (η' - η) σ(η)`, and the symmetrized divergence is
  `(η - η') (σ(η) - σ(η'))`.
-/

open Finset Real InformationTheory MathlibExt.Analysis.Convex.MirrorDescent
open Cslib.MachineLearning Cslib.MachineLearning.ExponentialFamily

namespace CSLibExtTest.MachineLearning.ExponentialFamilyKL

-- Test section: the divergence from a law to itself is zero.
example {X ι : Type*} [Fintype X] [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X]
    {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) (hpos : 0 < ∑ x, h x) (T : X → ι → ℝ) (η : ι → ℝ) :
    (klDiv ((densityFamily hh hpos T).law η) ((densityFamily hh hpos T).law η)).toReal = 0 := by
  rw [(klDiv_law_eq_bregman hh hpos T η η).2.1, bregman, sub_self, sub_self, map_zero, sub_zero]

-- Test section: the Bernoulli family, on `Bool` with statistic `b ↦ [b]`.
example (a b : ℝ) :
    (klDiv ((densityFamily (h := fun _ : Bool => (1 : ℝ)) (fun _ => zero_le_one) (by simp)
        (fun (x : Bool) (_ : Unit) => LogisticRegression.ind x)).law fun _ => a)
      ((densityFamily (h := fun _ : Bool => (1 : ℝ)) (fun _ => zero_le_one) (by simp)
        (fun (x : Bool) (_ : Unit) => LogisticRegression.ind x)).law fun _ => b)).toReal =
      softplus b - softplus a - (b - a) * sigmoid a := by
  rw [(klDiv_law_eq_bregman _ _ _ _ _).2.1, bregman,
    (hasFDerivAt_logPartition (fun _ => zero_le_one) (by simp) _ _).fderiv, dotL_apply,
    logPartition_bernoulli, logPartition_bernoulli]
  simp [dotProduct, mean_bernoulli]

-- Test section: the symmetrized Bernoulli divergence.
example (a b : ℝ) :
    (klDiv ((densityFamily (h := fun _ : Bool => (1 : ℝ)) (fun _ => zero_le_one) (by simp)
        (fun (x : Bool) (_ : Unit) => LogisticRegression.ind x)).law fun _ => a)
      ((densityFamily (h := fun _ : Bool => (1 : ℝ)) (fun _ => zero_le_one) (by simp)
        (fun (x : Bool) (_ : Unit) => LogisticRegression.ind x)).law fun _ => b)).toReal +
    (klDiv ((densityFamily (h := fun _ : Bool => (1 : ℝ)) (fun _ => zero_le_one) (by simp)
        (fun (x : Bool) (_ : Unit) => LogisticRegression.ind x)).law fun _ => b)
      ((densityFamily (h := fun _ : Bool => (1 : ℝ)) (fun _ => zero_le_one) (by simp)
        (fun (x : Bool) (_ : Unit) => LogisticRegression.ind x)).law fun _ => a)).toReal =
      (a - b) * (sigmoid a - sigmoid b) := by
  rw [(klDiv_law_eq_bregman _ _ _ _ _).2.2]
  simp [dotProduct, mean_bernoulli]

end CSLibExtTest.MachineLearning.ExponentialFamilyKL
