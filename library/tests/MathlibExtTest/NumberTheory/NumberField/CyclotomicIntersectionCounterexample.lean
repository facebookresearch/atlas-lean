/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.CyclotomicIntersectionCounterexample

open CyclotomicField Complex
open scoped IntermediateField

example : ℚ⟮((Real.sqrt 3 : ℝ) : ℂ)⟯ <
    ℚ⟮((Real.sqrt 3 : ℝ) : ℂ)⟯ ⊔ ℚ⟮I⟯ := third_fourth_over_sqrt_three.2.2.2

#print axioms third_fourth_over_sqrt_three
