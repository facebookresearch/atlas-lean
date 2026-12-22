/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryAnisotropicExtension

open QuadraticForm

example (a b c : ℚ) (h : ∀ x y z : ℚ, a*x^2+b*y^2+c*z^2 = 0 → x=0 ∧ y=0 ∧ z=0) :
    ∀ x y z w : ℚ, a*x^2+b*y^2+c*z^2+a*b*c*w^2 = 0 → x=0 ∧ y=0 ∧ z=0 ∧ w=0 :=
  (ternary_anisotropy_extend_det a b c).mp h

#print axioms ternary_anisotropy_extend_det
#print axioms exists_anisotropic_four_of_three
