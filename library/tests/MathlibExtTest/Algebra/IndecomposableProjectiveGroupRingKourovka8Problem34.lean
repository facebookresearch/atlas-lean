/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.IndecomposableProjectiveGroupRingKourovka8Problem34

open MathlibExt.Algebra.IndecomposableProjectiveGroupRingKourovka8Problem34Wanted
open MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted
  (IsIndecomposable)

example : indecomposableProjectiveIntegralGroupRingFG :=
  indecomposableProjectiveIntegralGroupRingFG_holds

example (G : Type) [Group G] [Finite G] (P : Type) [AddCommGroup P]
    [Module (MonoidAlgebra ℤ G) P] (hp : Module.Projective (MonoidAlgebra ℤ G) P)
    (h : IsIndecomposable (MonoidAlgebra ℤ G) P) : Module.Finite (MonoidAlgebra ℤ G) P :=
  indecomposableProjectiveIntegralGroupRingFG_holds G P hp h
