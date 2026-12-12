/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Module.IndecomposableModule

namespace IndecomposableModuleTest

open MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted

/-- An indecomposable module is non-zero. -/
example (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (h : IsIndecomposable R M) :
    Nontrivial M :=
  h.1

/-- In an indecomposable module, one part of any complementary pair of submodules is zero. -/
example (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (h : IsIndecomposable R M)
    (P Q : Submodule R M) (hPQ : IsCompl P Q) : P = ⊥ ∨ Q = ⊥ :=
  h.2 P Q hPQ

end IndecomposableModuleTest
