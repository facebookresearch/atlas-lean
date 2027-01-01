/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Defs

/-! # Repeating a view update with a total put -/

@[expose] public section

namespace Bidirectional.TotalPut

variable {S V : Type*}

/-- A total put `p` satisfies PutTwice if, for every source `s` and view `v`, updating
`p s v` with the same view `v` leaves it unchanged.

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*
(Section 3 (PutTwice))][fischer2015lenslaws] (not read; unverified). -/
def PutTwice (p : S → V → S) : Prop := ∀ s v, p (p s v) v = p s v

/-- PutTwice holds exactly when each fixed view induces an idempotent map on sources. -/
theorem putTwice_iff (p : S → V → S) :
    PutTwice p ↔ ∀ v, (fun s ↦ p s v) ∘ (fun s ↦ p s v) = (fun s ↦ p s v) :=
  ⟨fun h v ↦ funext fun s ↦ h s v, fun h s v ↦ congrFun (h v) s⟩

end Bidirectional.TotalPut
