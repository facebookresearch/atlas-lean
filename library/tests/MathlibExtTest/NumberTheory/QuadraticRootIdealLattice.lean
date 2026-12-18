/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticRootIdealLattice

open MetaMathlibExt QuadraticAlgebra

example (x : QuadraticAlgebra ℤ (-5) 0) :
    x ∈ Ideal.span {(3 : QuadraticAlgebra ℤ (-5) 0), (1 : QuadraticAlgebra ℤ (-5) 0)+omega} ↔
      (3:ℤ) ∣ x.re-x.im := by
  simpa using (quadratic_root_ideal_lattice_basis (A := -5) (B := 0) (m := 1) (p := 3)
    (by decide) (by decide) x).1
