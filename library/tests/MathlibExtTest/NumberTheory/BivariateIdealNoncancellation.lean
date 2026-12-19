/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BivariateIdealNoncancellation

open MetaMathlibExt Ideal MvPolynomial

example : X (R := ℤ) (0 : Fin 2) * X 1 ∉ Ideal.span {X 0 ^ 2, X 1 ^ 2} :=
  bivariate_ideal_noncancellation.2.1
