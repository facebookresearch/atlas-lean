/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BernoulliLayerOptimalEstimator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (n : ℕ) (f : Finset (Fin n) → ℝ)
    (centered : ∀ j : Fin (n+1), (∑ S∈(univ : Finset (Fin n)).powersetCard j.val,f S)=0)
    (t : ℝ) (pos : 0<t) :
    (∑ j : Fin (n+1),t^j.val*(∑ S∈(univ : Finset (Fin n)).powersetCard j.val,(f S)^2)) /
        (1+t)^n=0 → f=0 := by
  have res := bernoulli_layer_optimal_estimator n (fun _ => 0)
  have un := (res.2.1 f).mpr (by simpa using centered)
  have uniq := (res.2.2 f un t pos).2.2
  intro h; symm; apply uniq.mp; simpa using h.symm
