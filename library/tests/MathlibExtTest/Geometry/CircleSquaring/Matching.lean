/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.CircleSquaring.Matching

/-! # A torus bijection before lifting to the plane -/

open MeasureTheory Real MathlibExt.Geometry.CircleSquaring

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

example : ∃ e : disc (1 / 8) ≃ square (√π / 16),
    (Set.range fun x => (e x).val - x.val).Finite := by
  obtain ⟨_, ha, hb⟩ := (disc_sandwich.ae_uniform.and square_sandwich.ae_uniform).exists
  exact ha.matching hb
