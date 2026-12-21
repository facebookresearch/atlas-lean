/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.EvenClassNumberOne

open MetaMathlibExt

example : gaussClassNumber (-20) ≠ 1 := by
  apply (even_fundamental_class_number_one_iff (by decide) (show Even (-20 : ℤ) from ⟨-10,rfl⟩)
    (Or.inr ⟨-5, rfl, by rw [← Int.squarefree_natAbs]; decide +kernel, by decide⟩)).not.mpr
  decide
