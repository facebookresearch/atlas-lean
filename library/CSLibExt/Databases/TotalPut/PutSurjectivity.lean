/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Prod.Basic

/-! # Surjectivity of a total put -/

@[expose] public section

namespace Bidirectional.TotalPut

variable {S V : Type*}

/-- A total put `p` is surjective if every target source `t` can be obtained by updating
some source `s` with some view `v`. Both inputs may depend on `t`.

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*
(Section 3 (PutSurjectivity))][fischer2015lenslaws] (not read; unverified). -/
def PutSurjectivity (p : S → V → S) : Prop := ∀ t, ∃ s v, p s v = t

/-- Put surjectivity is surjectivity of the map from source-view pairs, by `Prod.exists'`.

Source: [The Mathlib Community, *Mathlib* (Prod.exists')][mathlib-v4-36-0]. -/
theorem putSurjectivity_iff (p : S → V → S) :
    PutSurjectivity p ↔ Function.Surjective (Function.uncurry p) :=
  forall_congr' fun t ↦ (Prod.exists' (p := fun s v ↦ p s v = t)).symm

end Bidirectional.TotalPut
