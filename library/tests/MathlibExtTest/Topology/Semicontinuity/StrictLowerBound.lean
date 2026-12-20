/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Semicontinuity.StrictLowerBound
import Mathlib.Basic.ENNReal.Basic

@[expose] public section

open Set
open scoped ENNReal

-- No sphere-nonemptiness assumption should be needed, even for the zero function.
example {X : Type*} [TopologicalSpace X] :
    (0 : ℝ≥0∞) < sInf ((fun _ : X => (0 : ℝ≥0∞)) '' ∅) := by
  apply (isCompact_empty.lt_sInf_image_iff_of_lowerSemicontinuousOn
    (lowerSemicontinuous_const.lowerSemicontinuousOn _) ENNReal.zero_lt_top).2
  simp

-- On a nonempty singleton a strict threshold cannot be replaced by a weak one.
example {X : Type*} [TopologicalSpace X] (x : X) (b : ℝ≥0∞) (hb : b < ⊤) :
    ¬ b < sInf ((fun _ : X => b) '' {x}) := by
  intro h
  exact (lt_irrefl b) (((isCompact_singleton (x := x)).lt_sInf_image_iff_of_lowerSemicontinuousOn
    (lowerSemicontinuous_const.lowerSemicontinuousOn _) hb).1 h x (mem_singleton x))
