/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ShallowRidgeNetwork

open Cslib.MachineLearning.OneHiddenLayerNet

-- Membership recovers the coordinate formula, with one choice of parameters for every input.
example (M q : ℕ+) (σ : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin q) → ℝ) :
    g ∈ shallowRidgeNetworkClass M q σ ↔
      ∃ (w : Fin M → EuclideanSpace ℝ (Fin q)) (b a : Fin M → ℝ),
        ∀ x, g x = ∑ j, a j * σ ((∑ i, w j i * x i) + b j) := by
  simp only [shallowRidgeNetworkClass, Set.mem_ofPred_eq, forward_oneHiddenLayerNet,
    PiLp.inner_apply, Real.inner_apply]

-- Zero output weights are allowed even for an activation that never vanishes.
example (M q : ℕ+) (σ : ℝ → ℝ) : (fun _ => 0) ∈ shallowRidgeNetworkClass M q σ := by
  refine ⟨0, 0, 0, fun x => ?_⟩
  simp [forward_oneHiddenLayerNet]

-- There is no independent output bias.
example (M q : ℕ+) : (fun _ => 1) ∉ shallowRidgeNetworkClass M q (fun _ => 0) := by
  rintro ⟨w, b, a, h⟩
  simpa [forward_oneHiddenLayerNet] using h 0
