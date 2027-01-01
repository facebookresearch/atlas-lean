/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.UnitDistanceCartesianPower

/-! # Tests for Cartesian powers of unit-distance graphs -/

open SimpleGraph

/-- Changing one letter follows an edge of the alphabet graph. -/
example : ((⊤ : SimpleGraph Bool).cartesianPower 2).Adj ![false, true] ![true, true] := by
  refine ⟨0, by simp, ?_⟩
  decide

/-- Two simultaneous changes do not give a Cartesian edge. -/
example : ¬ ((⊤ : SimpleGraph Bool).cartesianPower 2).Adj ![false, false] ![true, true] := by
  rintro ⟨i, _, he⟩
  fin_cases i
  · exact Bool.false_ne_true (he 1 (by decide))
  · exact Bool.false_ne_true (he 0 (by decide))

/-- The empty word needs only one point even when the alphabet is empty. -/
example : Nonempty (((⊥ : SimpleGraph Empty).cartesianPower 0).UnitDistEmbedding ℂ) :=
  (UnitDistEmbedding.subsingleton _ 0).cartesianPower 0
