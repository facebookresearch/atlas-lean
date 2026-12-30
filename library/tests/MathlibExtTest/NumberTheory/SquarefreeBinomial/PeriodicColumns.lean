/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.PeriodicColumns

open MathlibExt.NumberTheory.SquarefreeBinomial

example {n k K Z : ℕ} (hk : k ≤ K) (hn : k ≤ n) :
    passes Z (n + K.factorial * Z.factorial ^ 2) k ↔ passes Z n k := by
  apply passes_congr hk (hn.trans (Nat.le_add_right _ _)) hn
  exact Nat.add_mod_right _ _

example : 1 ∉ squareErrors 2 2 3 := by decide
