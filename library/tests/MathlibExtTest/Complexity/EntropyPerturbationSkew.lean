/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EntropyPerturbationSkew
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example {I : Type*} [Fintype I] (w x : I → ℝ) (mass : ∑ i,w i = 1)
    (center : (∑ i,w i*x i) = 0) :
    let y := fun t i => (1+t*x i)^2
    iteratedDeriv 3 (fun t => (∑ i,w i*(y t i*log (y t i)))-
      (∑ i,w i*y t i)*log (∑ i,w i*y t i)) 0 = 4*∑ i,w i*x i^3 := by
  simpa only [center,sub_zero] using (entropy_perturbation_skew w x mass).2
