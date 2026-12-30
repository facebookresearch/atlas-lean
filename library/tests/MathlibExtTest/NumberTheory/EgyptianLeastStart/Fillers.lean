/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.Fillers

/-!
# The first offer has a unique stage
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example {v : ℕ} (h : Pool 15 1500 v 60) : v = 15 :=
  pool_unique _ _ _ _ _ h
    (Or.inl ⟨⟨le_rfl, rfl⟩, by decide, le_rfl, 2, rfl⟩)

example {N : ℕ} (h : 1500 ≤ N) : modulus N 15 = modulus N 14 :=
  (filler (t := 15) (u := 14) h ⟨le_rfl, rfl⟩).1
