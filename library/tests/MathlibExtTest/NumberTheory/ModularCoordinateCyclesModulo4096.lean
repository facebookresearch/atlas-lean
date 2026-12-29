/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularCoordinateCyclesModulo4096
meta import MathlibExt.NumberTheory.ModularCoordinateCyclesModulo4096

open MetaMathlibExt.BuzzardCycles

-- Values of the map and of $i_4$, and the identity $F=i_4+16i_4^2$ at $w=1$.
#guard F 1 == 2377 && F 2 == 2530 && F 0 == 0
#guard iFour 1 == 3641 && iFour 1 + 16 * iFour 1 ^ 2 == F 1
-- Orbit data: $w=1$ has $m=3$, modulus 8 and period 512; zero is fixed.
#guard exponent 0 == 12 && exponent 1 == 3 && exponent 2 == 5 && exponent 8 == 9
#guard stride 1 == 8 && length 1 == 512 && length 0 == 1
#guard size (cls 1) == 512 && cls (F 1) == cls 1 && size (cls 0) == 1
#guard root (cls 0) == 0

#print axioms MetaMathlibExt.the_cycles_of_a_level_eight_modular_coordinate_modulo_4096
