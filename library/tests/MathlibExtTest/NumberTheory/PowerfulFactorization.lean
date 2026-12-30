/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerfulFactorization

open PowerfulFactorization

-- The factors need not be coprime: 32 = 2² · 2³.
example : Nat.IsKFull 2 32 :=
  bijection.1.mapsTo (x := (2, 2)) ⟨by decide, by decide, Nat.squarefree_two⟩

example {x : ℕ × ℕ} (hx : 0 < x.1 ∧ 0 < x.2 ∧ Squarefree x.2)
    (h : x.1 ^ 2 * x.2 ^ 3 = 1) : x = (1, 1) :=
  bijection.1.injOn hx bijection.2.1 (h.trans bijection.2.2.symm)
