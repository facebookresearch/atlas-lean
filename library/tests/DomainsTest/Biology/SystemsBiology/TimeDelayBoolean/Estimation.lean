/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.TimeDelayBoolean.Estimation

/-! # Tests of split and observed counts -/

open Domains.Biology.SystemsBiology.TimeDelayBoolean

example (i j : Cell) : column (counts (fun _ : Fin 2 => (i, j))) j = 2 := by
  rw [column_counts]
  simp [counts]

-- An excluded row receives no imputed counts, even for a nonempty column.
example {a : Parameters} {f : Cell} (ha : a ∈ face f) (N d : ℕ) (j : Cell)
    (h : 0 < columnMass a N j d) : splitMoment a N f j d / columnMass a N j d = 0 := by
  obtain ⟨h₁, h₂⟩ := conditional_split a ha.1.1 ha.1.2 N f j d h
  rw [h₁, h₂, joint, show a.2 f = 0 from ha.2]
  simp
