/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocalWordIdentityConnectedGroupKourovka18Problem71

/-! # Extract a failing pair for a word that holds on a nonempty open set -/

open MathlibExt.GroupTheory.LocalWordIdentityConnectedGroupKourovka18Problem71Wanted

example : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : T2Space G) (_ : ConnectedSpace G) (W : FreeGroup (Fin 2)) (U : Set (G × G)),
    IsOpen U ∧ U.Nonempty ∧ (∀ p ∈ U, FreeGroup.lift ![p.1, p.2] W = 1) ∧
      ∃ x y : G, FreeGroup.lift ![x, y] W ≠ 1 := by
  by_contra h
  apply localWordIdentityHoldsGlobally_refuted
  intro G g t tg sep conn W U ho hn hl x y
  by_contra hxy
  exact h ⟨G, g, t, tg, sep, conn, W, U, ho, hn, hl, x, y, hxy⟩
