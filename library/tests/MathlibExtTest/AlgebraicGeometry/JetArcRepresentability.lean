/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.JetArcRepresentability

/-! Truncation to order zero and change of model at the same order. -/

open AlgebraicGeometry MathlibExt.AlgebraicGeometry.JetArcFunctors
open WantedExt.AlgebraicGeometry.JetArcRepresentability

universe u

variable {k : Type u} [Field k] (X : OverBase k) (hX : IsFiniteTypeOverBase k X) (n : ℕ)

include hX in
example (N : JetModel k n X) (M : JetModel k 0 X) {U : M.scheme.left.Opens}
    (hU : IsAffineOpen U) :
    IsAffineOpen ((representedTruncation k (Nat.zero_le n) N M).left ⁻¹ᵁ U) := by
  have := jetTruncationAffine k X hX 0 n (Nat.zero_le n) N M
  exact hU.preimage _

include hX in
example (N M : JetModel k n X) : IsAffineHom (representedTruncation k (le_refl n) N M).left :=
  jetTruncationAffine k X hX n n (le_refl n) N M
