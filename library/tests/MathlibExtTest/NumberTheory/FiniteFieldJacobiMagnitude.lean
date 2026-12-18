/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteFieldJacobiMagnitude

example : jacobiSum (1 : MulChar (ZMod 2) ℂ) 1 = 0 :=
  (FiniteField.jacobiSum_eq_zero_iff _ _).mpr ⟨ZMod.card 2, rfl, rfl⟩

#print axioms FiniteField.norm_jacobiSum_cases
