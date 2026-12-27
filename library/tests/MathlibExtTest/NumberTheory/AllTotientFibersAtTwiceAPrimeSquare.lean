/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AllTotientFibersAtTwiceAPrimeSquare

open MetaMathlibExt

example (m : ℕ) : m.totient ≠ 98 := by
  have h := all_totient_fibers_at_twice_a_prime_square 7 (by decide) m
  simpa using h
