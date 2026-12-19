/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.PanterDitePointDensity

open InformationTheory MeasureTheory

-- The uniform density on a probability space has normalized cube-root density one.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :=
  panter_dite_point_density μ (fun _ => 1) (by simp) (by simp) (by simp)
