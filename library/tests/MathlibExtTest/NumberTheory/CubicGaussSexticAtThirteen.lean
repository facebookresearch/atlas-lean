/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CubicGaussSexticAtThirteen

open Polynomial MetaMathlibExt

example : ∃ χ : DirichletCharacter ℂ 13,
    minpoly ℚ (gaussSum χ ZMod.stdAddChar) = X^6 + 65*X^3 + 2197 := by
  obtain ⟨χ, _, _, _, _, hm, _⟩ :=
    the_sextic_minimal_polynomial_of_the_cubic_gauss_sum_modulo_thirteen
  exact ⟨χ, hm⟩
