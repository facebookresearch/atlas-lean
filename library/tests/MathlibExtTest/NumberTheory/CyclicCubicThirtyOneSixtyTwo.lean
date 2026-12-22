/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclicCubicThirtyOneSixtyTwo

open Polynomial MetaMathlibExt

example : Nat.card (X ^ 3 - C 31 * X + C 62 : ℚ[X]).Gal = 3 :=
  cyclic_cubic_thirty_one_sixty_two.2.2.1
