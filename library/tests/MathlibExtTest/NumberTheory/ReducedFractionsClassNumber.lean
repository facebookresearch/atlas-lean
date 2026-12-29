/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReducedFractionsClassNumber

#print axioms NumberField.classNumber_one_iff_SL2_first_column

open NumberField in
example : ∀ x : ℚ, ∃ M : Matrix.SpecialLinearGroup (Fin 2) (𝓞 ℚ), M 1 0 ≠ 0 ∧
    (M 0 0 : ℚ) / M 1 0 = x :=
  (classNumber_one_iff_SL2_first_column ℚ).mp Rat.classNumber_eq
