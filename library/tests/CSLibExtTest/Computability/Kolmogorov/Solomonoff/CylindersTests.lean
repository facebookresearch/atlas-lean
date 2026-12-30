/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Kolmogorov.Solomonoff.Cylinders
import CSLibExt.Probability.WordCylinders

open Cslib.Solomonoff

example : fair.real (cyl [true, false]) = (2 : ℝ)⁻¹ ^ 2 := fair_cyl _

example (U : Machine Bool) (hu : Universal U) :
    Semi (prior U) ∧ ¬ Mass (prior U) :=
  ⟨prior_semi U, prior_not_mass U hu⟩

example (U : Machine Bool) (x : List Bool) :
    prior U x = ∑' p : minimal U x, ((2 : ℝ)⁻¹) ^ p.val.length :=
  prior_eq_tsum U x

example (U T : Machine Bool) (hu : Universal U) :
    ∃ q : List Bool, ∀ (ω : ℕ → Bool) x,
      (Stream'.appendStream' q (asStream ω)).get ∈ event U x ↔ ω ∈ event T x :=
  universal_stream U hu T

example : fair = MathlibExt.Dynamics.ScottishBook116bWanted.coinMeasure := rfl

example (p : List Bool) : cyl p = Cslib.Automata.WordProbability.wordCylinder p := rfl
