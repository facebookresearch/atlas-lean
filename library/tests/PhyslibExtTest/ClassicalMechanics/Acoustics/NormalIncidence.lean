/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum
import PhyslibExt.ClassicalMechanics.Acoustics.NormalIncidence

/-!
# Normal incidence reflection checks

Check both components of the prediction for a matched interface and for a non-unit input.
-/

open Acoustics

/-- Equal impedances give zero reflected intensity for every positive incident intensity. -/
example (I : {x : ℝ // 0 < x}) :
    (normalIncidenceReflection ⟨2, by norm_num⟩ ⟨3, by norm_num⟩
      ⟨1, by norm_num⟩ ⟨6, by norm_num⟩ I).val = (0, 0) := by
  norm_num [normalIncidenceReflection, intensityReflectance]

/-- Impedances `1.34 × 10⁶` and `1.70 × 10⁶` reflect 81 out of 5776 intensity units. -/
example :
    (normalIncidenceReflection ⟨1000, by norm_num⟩ ⟨1340, by norm_num⟩
      ⟨1000, by norm_num⟩ ⟨1700, by norm_num⟩ ⟨5776, by norm_num⟩).val = (81 / 5776, 81) := by
  norm_num [normalIncidenceReflection, intensityReflectance]
