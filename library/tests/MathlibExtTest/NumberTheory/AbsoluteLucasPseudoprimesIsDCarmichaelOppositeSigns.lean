/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsDCarmichaelOppositeSigns

/-!
# Consequences of opposite Carmichael signs

These tests exclude opposite global signs when three divides the number or when the
number of prime factors is even, and check both directions of the local sign relation.
-/

open MetaMathlibExt

example {D D' : ℤ} {n : ℕ} (h : IsDCarmichael D n) (h' : IsDCarmichael D' n)
    (h3 : 3 ∣ n) : jacobiSym D n = jacobiSym D' n := by
  by_contra hs
  exact (isDCarmichael_opposite_signs h h' hs).2.2 h3

example {D D' : ℤ} {n : ℕ} (h : IsDCarmichael D n) (h' : IsDCarmichael D' n)
    (he : Even n.primeFactors.card) : jacobiSym D n = jacobiSym D' n := by
  by_contra hs
  exact (Nat.not_odd_iff_even.mpr he) (isDCarmichael_opposite_signs h h' hs).2.1

example {D D' : ℤ} {n p : ℕ} (h : IsDCarmichael D n) (h' : IsDCarmichael D' n)
    (hs : jacobiSym D n ≠ jacobiSym D' n) (hp : p ∈ n.primeFactors) :
    (jacobiSym D p = 1 → jacobiSym D' p = -1) ∧
      (jacobiSym D p = -1 → jacobiSym D' p = 1) := by
  have hl := (isDCarmichael_opposite_signs h h' hs).1 p hp
  constructor <;> intro he <;> simpa [he] using hl

example {D D' : ℤ} {n p : ℕ} (h : IsDCarmichael D n) (h' : IsDCarmichael D' n)
    (hs : jacobiSym D n ≠ jacobiSym D' n) (hp : p ∈ n.primeFactors) :
    jacobiSym D p = -jacobiSym D' p := by
  exact (isDCarmichael_opposite_signs h' h hs.symm).1 p hp
