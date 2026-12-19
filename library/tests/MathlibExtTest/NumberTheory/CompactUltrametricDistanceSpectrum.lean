/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompactUltrametricDistanceSpectrum

open MetaMathlibExt Set Filter
open scoped Topology

example {X : Type*} [MetricSpace X] [IsUltrametricDist X] {s : Set X} (hs : IsCompact s)
    (y : X) (hy : y ∈ s) : ¬ AccPt (1 : ℝ) (𝓟 ((fun x ↦ dist x y) '' s)) :=
  ((compact_ultrametric_distance_spectrum hs y).2 hy).2 1 zero_lt_one
