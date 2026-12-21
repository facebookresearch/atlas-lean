/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.FiniteNormFibers

example (K L : Type*) [Field K] [Field L] [Algebra K L] [Finite K] [Finite L]
    (h : Module.finrank K L = 2) : Nat.card {x : L // Algebra.norm K x = 1} = Nat.card K + 1 := by
  classical
  simpa using (FiniteField.quadratic_norm_fibers K L h).2.2 1
