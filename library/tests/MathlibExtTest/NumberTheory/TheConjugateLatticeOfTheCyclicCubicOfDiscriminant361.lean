/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TheConjugateLatticeOfTheCyclicCubicOfDiscriminant361

open MetaMathlibExt IntermediateField

example {K : Type*} [Field K] [CharZero K] (r : K) (h : r ^ 3 + 2 * r ^ 2 - 5 * r + 1 = 0)
    (gen : ℚ⟮r⟯ = ⊤) : IsGalois ℚ K :=
  (the_conjugate_lattice_of_the_cyclic_cubic_of_discriminant_361 r h gen).2.2.1
