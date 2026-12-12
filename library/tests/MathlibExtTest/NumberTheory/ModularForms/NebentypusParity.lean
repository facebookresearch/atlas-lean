/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.NebentypusParity

#check @ModularForm.neg_one_eq_of_transform
#check @ModularForm.HasNebentypus.neg_one_eq
#check @CuspForm.HasNebentypus.neg_one_eq

open CongruenceSubgroup

-- The nebentypus of a nonzero form of weight `1` is odd.
example (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) 1)
    (hf : ModularForm.HasNebentypus χ f) (hf0 : f ≠ 0) : χ (-1) = -1 := by
  simpa using hf.neg_one_eq hf0

-- The nebentypus of a nonzero cusp form of weight `2` is even.
example (N : ℕ) (χ : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) 2)
    (hf : CuspForm.HasNebentypus χ f) (hf0 : f ≠ 0) : χ (-1) = 1 := by
  simpa using hf.neg_one_eq hf0
