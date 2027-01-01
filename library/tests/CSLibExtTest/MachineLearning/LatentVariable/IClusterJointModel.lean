/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LatentVariable.IClusterJointModel

/-! # Fitting and initialization of the joint iCluster model -/

open Cslib.MachineLearning Cslib.MachineLearning.LatentVariable
open Cslib.MachineLearning.LatentVariable.SharedGaussianScores

variable {T d n K : ℕ} (hK : 0 < K) (lam : NNReal) (X : Matrix (Fin d) (Fin n) ℝ)
    (initial : Model T d (K - 1)) (a₀ : Fin n → Fin K)
    (c₀ : Fin K → EuclideanSpace ℝ (Fin (K - 1)))

/-- With no updates the fitted model and the scores belong to the supplied parameters. -/
example :
    let out := (iClusterJointLatentVariableModel hK lam X initial 0
      ⟨initial, by rw [iClusterFit]⟩ a₀ c₀).val
    out.1 = initial ∧ out.2.1 = initial.fittedScores X := by
  let z := iClusterJointLatentVariableModel hK lam X initial 0
    ⟨initial, by rw [iClusterFit]⟩ a₀ c₀
  have he : initial = z.val.1 := Option.some.inj ((iClusterFit.eq_1 ..).symm.trans z.property.1)
  have hs : z.val.2.1 = z.val.1.fittedScores X := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := z.property
    exact hs
  exact ⟨he.symm, hs.trans (congrArg (fun m : Model T d (K - 1) => m.fittedScores X) he.symm)⟩

/-- Lloyd's first update uses the given labels, not an arbitrary starting partition. -/
example (r : ℕ) (hf : ∃ m, iClusterFit lam X initial r = some m) :
    let out := (iClusterJointLatentVariableModel hK lam X initial r hf a₀ c₀).val
    out.2.2.1 0 = a₀ ∧ out.2.2.2 0 = c₀ ∧ out.2.2.2 1 =
      KMeans.centers (fun j => WithLp.toLp 2 (out.2.1.col j)) a₀ := by
  let z := iClusterJointLatentVariableModel hK lam X initial r hf a₀ c₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, hc, run⟩ := z.property
  exact ⟨ha, hc, (run 0).1.trans (congrArg _ ha)⟩
