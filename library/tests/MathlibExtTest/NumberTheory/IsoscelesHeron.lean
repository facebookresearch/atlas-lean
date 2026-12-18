/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IsoscelesHeron

open MathlibExt.NumberTheory

-- The 13,13,10 triangle comes from two 5,12,13 right triangles.
example : 16 * 60^2 + 10^4 = 4 * 13^2 * 10^2 :=
  (isosceles_heron_iff (a := 13) (b := 10) (K := 60) (by decide) (by decide)).2
    ⟨5, 12, by decide, by decide, rfl, rfl, rfl⟩

#print axioms isosceles_heron_iff
#print axioms not_equilateral_heron
