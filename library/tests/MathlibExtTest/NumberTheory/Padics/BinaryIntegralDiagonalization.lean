/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.BinaryIntegralDiagonalization

example (a b c : ℤ_[3]) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ_[3],
    IsUnit M.det ∧ (M.transpose * !![a,b;b,c] * M).IsDiag :=
  PadicInt.binary_integral_diagonalization (by decide) a b c
