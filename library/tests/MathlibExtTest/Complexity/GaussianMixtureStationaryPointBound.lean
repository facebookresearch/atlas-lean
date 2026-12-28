/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianMixtureStationaryPointBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (m w : Fin 2 → ℝ) (distinct : Function.Injective m) (pos : ∀ i,0<w i)
    (v : ℝ) (pv : 0<v) (x : Fin 4 → ℝ) (inc : StrictMono x) :
    let f := fun t => ∑ i,w i*exp (-((t-m i)^2)/(2*v))
    ¬∀ j,deriv f (x j)=0 := by
  intro f all; obtain ⟨j,h⟩ := (gaussian_mixture_stationary_point_bound (by decide : 0<2)
    m w distinct pos v pv).2 x inc
  exact h (all j)
