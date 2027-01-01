/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Pattern

/-!
# Exposed and shared columns
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes Streets

private def boundary (w : Bool) : Mode := ⟨false, false, w, false, false, false⟩

private def leftPin : Stamp := ⟨⟨(85, 0), .south⟩, .last .pin⟩

example : leftPin ∈ borderRoutes (boundary true) := by decide +kernel

example : leftPin ∉ plan (boundary false) := by
  intro h
  exact (by decide +kernel : ¬region (boundary false) leftPin) (plan_region h)

example (a : Mode) : (plan a).Nodup := (plan_ok a).distinct
