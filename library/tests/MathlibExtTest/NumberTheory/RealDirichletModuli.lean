/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RealDirichletModuli

open DirichletCharacter

example (χ : DirichletCharacter ℂ 8) (a : ZMod 8) : χ a = 0 ∨ χ a = 1 ∨ χ a = -1 :=
  (all_real_iff_dvd_twenty_four 8 (by decide)).mpr (by decide) χ a

#print axioms all_real_iff_dvd_twenty_four
