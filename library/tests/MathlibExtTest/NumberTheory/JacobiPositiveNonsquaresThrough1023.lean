/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiPositiveNonsquaresThrough1023
meta import MathlibExt.NumberTheory.JacobiPositiveNonsquaresThrough1023

#print axioms MetaMathlibExt.positive_jacobi_symbols_on_nonsquares_through_modulus_1023

open MetaMathlibExt.SteinJacobi in
-- At index 3 the modulus is 9: six residues have Jacobi symbol +1, three are unit squares.
#guard n 3 == 9 && (positive 3).card == 6 && (squares 3).card == 3 && missing 3 == 3
