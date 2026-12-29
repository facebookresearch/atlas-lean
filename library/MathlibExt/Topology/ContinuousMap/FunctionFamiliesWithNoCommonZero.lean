/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Defs

/-!
# Function families with no common zero

For a type `X`, a family `F : Set (X → ℂ)` vanishes at no point when for every `x : X` there
exists `f ∈ F` with `f x ≠ 0`. This module packages that predicate together with its defining
equivalence.

## Main statements

* `WantedExt.Topology.FunctionFamiliesWithNoCommonZeroWanted.VanishesAtNoPoint`: the predicate
  on families `Set (X → ℂ)` bundled with its defining equivalence.

## References

* [J. Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II* (v6.3, §11.7,
  Definition 11.7.7(ii), p. 184)][lebl2026basic2] (not read; unverified)
-/

@[expose] public section

namespace WantedExt.Topology.FunctionFamiliesWithNoCommonZeroWanted

/-- **Function families with no common zero.** A family `F : Set (X → ℂ)` vanishes at no
point if, for every `x : X`, there exists `f ∈ F` such that `f x ≠ 0`. The predicate
`VanishesAtNoPoint` is defined by exactly this condition.

Source: [J. Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II* (v6.3, §11.7,
Definition 11.7.7(ii), p. 184)][lebl2026basic2] (not read; unverified). The definition witness
is derived here. -/
def VanishesAtNoPoint (X : Type*) :
    {P : Set (X → ℂ) → Prop //
      ∀ F : Set (X → ℂ), P F ↔ ∀ x : X, ∃ f ∈ F, f x ≠ 0} :=
  ⟨fun F => ∀ x : X, ∃ f ∈ F, f x ≠ 0, fun _ => Iff.rfl⟩

end WantedExt.Topology.FunctionFamiliesWithNoCommonZeroWanted
