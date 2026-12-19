/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteFieldGaussMagnitude

example {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (h : ψ ≠ 1) :
    gaussSum χ ψ ≠ 0 := fun hz => h ((FiniteField.gaussSum_eq_zero_iff χ ψ).mp hz).1

#print axioms FiniteField.norm_gaussSum_cases
