/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LandauUniqueReducedForm

open MetaMathlibExt BinaryQuadraticForm

example (a b c : ℤ) (h : IsGaussReduced a b c) (hd : discrim a b c = -28)
    (hp : Int.gcd (Int.gcd a b : ℤ) c = 1) : (a, b, c) = (1, 0, 7) :=
  (((landau_unique_reduced_form_neg_four_n 7 (by decide)).mpr (by decide) a b c).mp ⟨h, hd, hp⟩)
