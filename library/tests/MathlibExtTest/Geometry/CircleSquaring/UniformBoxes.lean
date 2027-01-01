/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.CircleSquaring.UniformBoxes

/-! # One family of generators for both figures -/

open MeasureTheory MathlibExt.Geometry.CircleSquaring Real

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

example : ∃ g : Axes, Uniform g (disc (1 / 8)) ∧ Uniform g (square (√π / 16)) :=
  (disc_sandwich.ae_uniform.and square_sandwich.ae_uniform).exists

example {g : Axes} (h : Uniform g (disc (1 / 8))) :
    ∃ L : ℕ, 0 < L ∧ ∀ x : Torus, ∃ u : Fin 10 → Fin L, x + shift g (word u) ∈ disc (1 / 8) :=
  h.reaches
