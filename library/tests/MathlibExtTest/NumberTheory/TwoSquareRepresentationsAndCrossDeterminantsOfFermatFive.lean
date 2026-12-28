/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoSquareRepresentationsAndCrossDeterminantsOfFermatFive

open MetaMathlibExt

example : (2 ^ 32 + 1).gcd (65536 * 20449 + 62264) = 641 :=
  two_square_representations_and_cross_determinants_of_fermat_five.2.2.2.2.2.1
