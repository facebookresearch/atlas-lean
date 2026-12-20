/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SolitaryPrimePowers

open MetaMathlibExt

example (n : ℕ) (hn : 0 < n) (h : n.abundancyIndex = (25 : ℕ).abundancyIndex) : n = 25 :=
  (prime_pow_abundancy_eq_iff (by decide : Nat.Prime 5) 2 hn).mp h
