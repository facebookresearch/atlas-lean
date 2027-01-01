/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.SumsOfSquares

/-!
# Mapping sums of squares

Maps preserving `0`, `+` and `*`, in particular ring homomorphisms, preserve
finite sums of squares. This algebraic fact uses no order and allows the
existing `IsSumSq.nonneg` theorem to be applied after polynomial evaluation.
-/

@[expose] public section

/-- A map preserving `0`, `+` and `*` sends a sum of squares to a sum of squares,
without any order, commutativity, associativity or unit assumption. A ring
homomorphism between semirings is the special case `f : R →+* S`. -/
theorem IsSumSq.map {R S F : Type*} [Add R] [Mul R] [Zero R] [Add S] [Mul S] [Zero S]
    [FunLike F R S] [ZeroHomClass F R S] [AddHomClass F R S] [MulHomClass F R S] {p : R}
    (hp : IsSumSq p) (f : F) : IsSumSq (f p) := by
  induction hp with
  | zero => simpa only [map_zero] using (IsSumSq.zero : IsSumSq (0 : S))
  | sq_add a hs ih => simpa only [map_add, map_mul] using IsSumSq.sq_add (f a) ih
