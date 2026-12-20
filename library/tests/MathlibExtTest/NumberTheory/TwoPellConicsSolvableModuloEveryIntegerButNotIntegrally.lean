/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoPellConicsSolvableModuloEveryIntegerButNotIntegrally

open MetaMathlibExt

example : ∃ x y : ZMod 65, x ^ 2 - 194 * y ^ 2 = -1 :=
  (two_pell_conics_solvable_modulo_every_integer_but_not_integrally.2.2.2.2 65 (by decide)).2
