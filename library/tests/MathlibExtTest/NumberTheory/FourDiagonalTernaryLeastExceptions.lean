/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourDiagonalTernaryLeastExceptions

open MetaMathlibExt

example : ¬ ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 = 14 :=
  (four_diagonal_ternary_least_exceptions 2).1.2
