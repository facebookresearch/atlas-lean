/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.AbianBrown
import Mathlib.Order.Lattice.Nat

/-! # Abian–Brown on an order without a least element -/

/-- In the reverse order on the naturals, every nonempty chain has a supremum but the
empty chain does not. In the usual order the resulting fixed point lies below `n`. -/
example {f : ℕ → ℕ} (hf : Monotone f) {n : ℕ} (hn : f n ≤ n) : ∃ p ≤ n, f p = p := by
  let : ChainCompletePartialOrder ℕᵒᵈ :=
    { cSup := fun c ↦ sSup c.carrier
      le_cSup := fun _ _ hx ↦ le_csSup (OrderTop.bddAbove _) hx
      cSup_le := fun c _ h ↦ csSup_le c.Nonempty' h }
  exact hf.dual.exists_ge_isFixedPt hn
