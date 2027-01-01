/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Paths

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Core

-- Even a switch of width one has two disjoint contours before attachment.
example (h : (1 : ℕ) ≤ 6) : ¬ (sewing 1 false).seams.contour.SameCycle
    (mark h false 0) (mark h false 1) := by
  intro e
  obtain ⟨s, _, unique⟩ := closed_core (by decide) h (mark h false 0)
  exact (by decide : (0 : Fin 2) ≠ 1) ((unique 0 .rfl).trans (unique 1 e).symm)
