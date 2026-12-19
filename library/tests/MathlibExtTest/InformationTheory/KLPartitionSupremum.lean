/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.KLPartitionSupremum

open MeasureTheory InformationTheory
open scoped ENNReal

-- A measurable cell charged only by P witnesses infinite divergence, even for just two labels.
example {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (f : α → Fin 2) (hf : Measurable f) (i : Fin 2)
    (hq : Q (f ⁻¹' {i}) = 0) (hp : P (f ⁻¹' {i}) ≠ 0) : klDiv P Q = ∞ := by
  rw [klDiv_eq_iSup_partition_sum]
  apply top_unique
  refine le_iSup_of_le 2 (le_iSup_of_le f (le_iSup_of_le hf ?_))
  rw [ite_eq_left ⟨i, hq, hp⟩]
