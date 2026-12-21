/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalFunctionAnisotropy
import Mathlib.Algebra.Field.ZMod

open MathlibExt.NumberTheory

example (a : Fin 3 → ZMod 2) (h : ∃ x : Fin 3 → RatFunc (ZMod 2), x ≠ 0 ∧
    ∑ i, RatFunc.C (a i) * x i ^ 2 = 0) : ∃ y : Fin 3 → ZMod 2, y ≠ 0 ∧
    ∑ i, a i * y i ^ 2 = 0 := (diagonal_isotropy_ratFunc_iff a).mp h

#print axioms diagonal_isotropy_ratFunc_iff
