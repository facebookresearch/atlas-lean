/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.DoublyTransitivePeriodicStabilizerKourovka10Problem64

/-! Check the named proposition and that the witness has a nontrivial action. -/

open MathlibExt.GroupTheory.DoublyTransitivePeriodicStabilizerKourovka10Problem64Wanted

example : doublyTransitiveNonperiodicPeriodicStabilizer :=
  doublyTransitiveNonperiodicPeriodicStabilizer_holds

example : ∃ (G X : Type) (_ : Group G) (_ : MulAction G X) (g : G) (x : X),
    ¬ IsOfFinOrder g ∧ g • x ≠ x := by
  obtain ⟨G, X, _, _, _, _, ⟨g, hg⟩, x, hx⟩ :=
    doublyTransitiveNonperiodicPeriodicStabilizer_holds
  exact ⟨G, X, _, inferInstance, g, x, hg, fun e => hg (hx _ (MulAction.mem_stabilizer_iff.mpr e))⟩
