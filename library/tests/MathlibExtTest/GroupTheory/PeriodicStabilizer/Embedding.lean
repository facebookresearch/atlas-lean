/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Embedding

/-! The injection on a factor also separates any two of its letters. -/

open Monoid Monoid.CoprodI MathlibExt.GroupTheory.PeriodicStabilizer

example {H Q : Type} [Group H] [Group Q] {K : Bool → Type} [∀ i, Group (K i)]
    {j : Bool → H →* CoprodI K} {S : Bool → CoprodI K → CoprodI K → CoprodI K → CoprodI K → Prop}
    {A : CoprodI K → ℕ} {π : CoprodI K →* Q} (ker : π.ker = relations j S)
    (ty : Typed (factor K) j S) (rules : Rules j S A) (i : Bool) {a b : K i}
    (e : π (of a) = π (of b)) : a = b :=
  of_injective i (factor_injective ker ty rules i ⟨a, rfl⟩ ⟨b, rfl⟩ e)
