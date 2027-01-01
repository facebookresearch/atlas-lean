/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Defs

/-! # Injectivity of a total put in the view -/

@[expose] public section

namespace Bidirectional.TotalPut

variable {S V : Type*}

/-- A total put `p` is injective in the view if, for each fixed source `s`, distinct views
produce distinct updated sources. No get function is assumed.

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*
(Section 3, PutInjectivity)][fischer2015lenslaws] (not read; unverified). -/
def PutInjectivity (p : S → V → S) : Prop := ∀ s, Function.Injective (p s)

/-- `PutInjectivity` expands `Function.Injective` at the same source on both sides. -/
theorem putInjectivity_iff (p : S → V → S) :
    PutInjectivity p ↔ ∀ s v w, p s v = p s w → v = w :=
  ⟨fun h s _ _ e ↦ h s e, fun h s _ _ ↦ h s _ _⟩

end Bidirectional.TotalPut
