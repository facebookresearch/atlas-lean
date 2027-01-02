/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoReducedFormCyclesOfLengthNinetySeven
meta import MathlibExt.NumberTheory.TwoReducedFormCyclesOfLengthNinetySeven
import Mathlib.LinearAlgebra.Matrix.Notation

#print axioms MetaMathlibExt.two_cycles_of_ninety_seven_reduced_quadratic_forms

open MetaMathlibExt.PersiflageForms

-- `disc`, `level` and `source` at the first index of the discriminant $-5519$ cycle.
#guard disc (1, 1, 1380) == -5519
#guard level false 0 == 3 && level true 0 == 37
#guard source false 0 == (3, 1, 460)

-- `changeVars` on the substitution $(x,y)\mapsto(x+y,y)$.
#guard changeVars (1, 1, 1380) !![1, 1; 0, 1] == (1, 3, 1382)

-- The tabulated data: the last representative is principal, and the first witness carries the
-- first source form to the first representative with determinant one.
#guard rep false 96 == (1, 1, 1380) && rep true 96 == (1, 1, 460631)
#guard changeVars (source false 0) (witness false 0) == rep false 0
#guard (witness false 0).det == 1
