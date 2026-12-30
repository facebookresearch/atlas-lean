/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ScottishBook90.ComplexRoots
import Mathlib.Analysis.Complex.Polynomial.Basic

open LieAlgebra Set

variable {L : Type*} [LieRing L]

example (x y : L) : adBracketFamily x y (.inl 0) = ⁅x, y⁆ := rfl

example (x y : L) : adBracketFamily x y (.inr (0, 1)) = ⁅⁅x, y⁆, ⁅x, ⁅x, y⁆⁆⁆ := rfl

example [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L] :
    ∃ x y : L, Submodule.span ℂ (range (adBracketFamily x y)) = ⊤ :=
  exists_span_adBracketFamily ℂ L
