/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FirstPositiveHermiteDefect

open MetaMathlibExt

example : IsLeast {n : ℤ | 0 < n ∧ ∃ x y : ℤ, 5*x^2+4*x*y+5*y^2=n} 5 := by
  exact (the_first_positive_hermite_defect_of_an_integral_binary_quadratic_form 5 (by decide)).1
