/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DyadicCellAlignment
import Mathlib.Tactic

open Finset InformationTheory

-- For width eight and interval length ten, five of eight phases cost a bit.
-- A half-period shift leaves just two phases costing both intervals a bit.
example : let bad := fun u : ℕ => 8+2 < (u+2+1)%8+8
    ((range 8).filter bad).card=5 ∧ ((range 8).filter fun u => bad u ∧ bad ((u+4)%8)).card=2 := by
  intro bad
  have h := dyadic_cell_alignment 4 2 4 (by decide) (by decide) (by decide)
  exact ⟨h.2.1,h.2.2⟩
