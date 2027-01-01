/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.OeisA357506

/-! # Concrete checks of the Apéry cube product -/

open MathlibExt.NumberTheory.OeisA357506Wanted

example : Nat.ModEq 243 (aperyCubeProduct 3) 27 :=
  apery_cube_product_prime_congruence_holds 3 (by decide) (by decide)

example : Nat.ModEq 16807 (aperyCubeProduct 7) 27 :=
  apery_cube_product_prime_congruence_holds 7 (by decide) (by decide)
