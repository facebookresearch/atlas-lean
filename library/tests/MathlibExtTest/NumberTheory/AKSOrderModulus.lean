/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AKSOrderModulus

open MathlibExt.NumberTheory

example : ∃ r : ℕ, r.Prime ∧ ¬ r ∣ 10 ∧ 4 < orderOf (10 : ZMod r) := by
  obtain ⟨r, hp, hd, ho, _⟩ := exists_small_prime_large_order (by decide : 1 < 10) (by decide : 0 < 4)
  exact ⟨r,hp,hd,ho⟩

#print axioms exists_small_prime_large_order
