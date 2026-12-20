/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeCubesAtThree

open MathlibExt.NumberTheory

example (e : ℕ) : ∃ x y z : ℤ, x^3+y^3+z^3 ≡ 42 [ZMOD 3^e] :=
  (three_cubes_three_power_iff 42).2 (by decide) e

#print axioms three_cubes_mod_nine
#print axioms three_cubes_three_power_iff
