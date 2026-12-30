/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Order

/-!
# A corner with its wire before or after it
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization Layout Layout.StripChain

private def corner (p : Z) : Site := ⟨p, (0, 0), .corner (1, 1) (2, 2)⟩

example : UsesWire corner [(0, 0), (1, 0), (1, 1)] := by
  intro i hi
  have : i = 0 := by simp at hi; omega
  subst i
  exact .inl rfl

example : UsesWire corner [(1, 1), (1, 0), (0, 0)] := by
  intro i hi
  have : i = 0 := by simp at hi; omega
  subst i
  exact .inr rfl

example : ¬ UsesWire corner [(1, 1), (1, 0), (2, 2)] := by
  intro h
  simpa [corner] using h 0 (by decide)
