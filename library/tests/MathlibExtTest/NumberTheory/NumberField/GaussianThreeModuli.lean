/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.GaussianThreeModuli

example : (⟨1,1⟩ : GaussianInt) ∣ (353 : GaussianInt)-1 ∧
    (⟨3,2⟩ : GaussianInt) ∣ (353 : GaussianInt)-2 ∧
    (⟨3,4⟩ : GaussianInt) ∣ (353 : GaussianInt)-3 :=
  (GaussianInt.three_gaussian_congruences.2.2.2.2 353).mpr (by simp)
