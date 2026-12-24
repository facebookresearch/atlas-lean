/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.UnicellularMapGluePaths
import Mathlib.Tactic.NormNum

/-!
# Tests for the glue-path coefficients of unicellular maps

Concrete checks of the definitions of
`MathlibExt.Combinatorics.Enumerative.UnicellularMapGluePaths`: the glue-path coefficients
`a_t^{(g)}` for `g ≤ 3` and `t < g`; the vanishing of `a_t^{(0)}` for `t = 0, 3` and of
`a_t^{(g)}` for `(g, t) = (1, 1), (2, 2), (3, 3), (3, 5)`; the value `κ_1^{(2)} = 105` of
`κ_t^{(g)} = a_t^{(g)} Cat(2g + t)` and, for `(g, t) = (3, 2), (2, 0)`, the equality of
`κ_t^{(g)}` with the coefficient `κ_g(2g + t)` of the Harer–Zagier series; the glue-path series for
`g ≤ 2`; and the number `chordCount 1 3 = 10` of linear chord diagrams of genus `1` with `3`
chords.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.UnicellularMapGluePaths

open MetaMathlibExt.HarerZagier MetaMathlibExt.UnicellularMap

/-! ### Glue-path coefficients -/

example : gluePathCoeff 1 0 = 1 / 2 := by decide +kernel
example : gluePathCoeff 2 0 = 3 / 2 := by decide +kernel
example : gluePathCoeff 2 1 = 5 / 2 := by decide +kernel
example : gluePathCoeff 3 0 = 45 / 4 := by decide +kernel
example : gluePathCoeff 3 1 = 42 := by decide +kernel
example : gluePathCoeff 3 2 = 35 := by decide +kernel
example : gluePathCoeff 1 0 ≠ 0 := by decide +kernel
example : gluePathCoeff 3 0 ≠ 45 := by decide +kernel

/-! ### Vanishing for genus `0` and for `t ≥ g` -/

example : gluePathCoeff 0 0 = 0 := by decide +kernel
example : gluePathCoeff 0 3 = 0 := by decide +kernel
example : gluePathCoeff 1 1 = 0 := by decide +kernel
example : gluePathCoeff 2 2 = 0 := by decide +kernel
example : gluePathCoeff 3 3 = 0 := by decide +kernel
example : gluePathCoeff 3 5 = 0 := by decide +kernel

/-! ### The products `κ_t^{(g)}` and the coefficients `κ_g(n)` -/

example : gluePathCoeff 2 1 * catalan 5 = 105 := gluePathCoeff_mul_catalan_values.2.2.1

example : kappa 3 8 = gluePathCoeff 3 2 * catalan 8 :=
  kappa_eq_gluePathCoeff_mul_catalan (g := 3) (t := 2) (by norm_num) (by norm_num)

example : kappa 2 4 = gluePathCoeff 2 0 * catalan 4 :=
  kappa_eq_gluePathCoeff_mul_catalan (g := 2) (t := 0) (by norm_num) (by norm_num)

/-! ### The glue-path series -/

example : gluePathFormula 0 = 0 := by
  simp [gluePathFormula]

example : gluePathFormula 1 = PowerSeries.X ^ 2 * centralBinomSeries ^ 5 :=
  gluePathFormula_one

example : gluePathFormula 2 = chordFormula 2 :=
  gluePathFormula_eq_chordFormula (by norm_num)

/-! ### Linear chord diagrams of genus one with three chords -/

example : chordCount 1 3 = 10 := chordCount_one_two_and_three.2
example : chordCount 1 3 ≠ 9 := by decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.UnicellularMapGluePaths
