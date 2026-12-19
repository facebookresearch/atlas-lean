/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.DiscriminantNineteen

-- The norm on the discriminant −19 ring represents 5 on its defining generator.
example : (⟨0,1⟩ : QuadraticAlgebra ℤ (-5) 1).norm = 5 := by decide

example : IsPrincipalIdealRing (QuadraticAlgebra ℤ (-5) 1) :=
  QuadraticAlgebra.discr_neg_nineteen_principal_not_euclidean.2.1
