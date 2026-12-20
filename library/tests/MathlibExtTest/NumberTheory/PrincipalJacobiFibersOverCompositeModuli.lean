/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrincipalJacobiFibersOverCompositeModuli

open MetaMathlibExt

example : Nat.card {a : ZMod 45 // IsUnit a ∧ IsUnit ((5 : ZMod 45) - a)} = 12 := by
  simpa using (principal_jacobi_fibers_over_composite_moduli 45 5 (by decide)).2
