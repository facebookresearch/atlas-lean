/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Operations

/-! # Source stability of a total put -/

@[expose] public section

namespace Bidirectional.TotalPut

variable {S V : Type*}

/-- A total put `p` is source-stable if every source `s` has a view whose update leaves `s`
unchanged. The view may depend on `s` and need not be unique.

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*
(Section 3, SourceStability)][fischer2015lenslaws] (not read; unverified). -/
def SourceStability (p : S → V → S) : Prop := ∀ s, ∃ v, p s v = s

/-- Source stability means that each `s` lies in the range of `p s`, by `Set.mem_range`.

Source: [The Mathlib Community, *Mathlib* (Set.mem_range)][mathlib-v4-36-0]. -/
theorem sourceStability_iff (p : S → V → S) :
    SourceStability p ↔ ∀ s, s ∈ Set.range (p s) :=
  forall_congr' fun _ ↦ Set.mem_range.symm

end Bidirectional.TotalPut
