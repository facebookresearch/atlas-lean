/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.FiniteStateConjugacy.Extension

open Cslib.FiniteStateConjugacy

-- A conflicting request fails even in the absence of forbidden patterns.
example (a : Site Bool) (p : Point) :
    project [(a, true), (a, false)] (cursor p) ∈ generated (relations ∅) := by
  rw [extension_iff]
  rintro ⟨ω, h, -⟩
  have ht : ω a = true := h (a, true) (by simp)
  have hf : ω a = false := h (a, false) (by simp)
  exact Bool.false_ne_true (hf.symm.trans ht)

-- A single bit can always be extended with no forbidden patterns, at any cursor.
example (a : Site Bool) (b : Bool) (p : Point) :
    project [(a, b)] (cursor p) ∉ generated (relations ∅) := by
  rw [extension_iff]
  exact fun h => h ⟨fun _ => b, by simp [Agrees], by simp [Avoids]⟩
