/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.InvariantSubspaceLattice

open Module Submodule

namespace MathlibExtTest.LinearAlgebra.Eigenspace.InvariantSubspaceLattice

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : End K V) (hT : ⨆ a : K, T.eigenspace a = ⊤)

-- Two invariant subspaces can be compared by testing containment in each eigenspace separately.
example (U W : T.invtSubmodule) : U ≤ W ↔ ∀ a : T.Eigenvalues,
    U.val.comap (T.eigenspace (a : K)).subtype ≤ W.val.comap (T.eigenspace (a : K)).subtype :=
  (T.invtSubmoduleOrderIsoEigenspaces hT).le_iff_le.symm

-- An arbitrary family, not only one obtained from an invariant subspace, has exactly its chosen
-- intersections after summation in V.
example (A : (a : T.Eigenvalues) → Submodule K (T.eigenspace (a : K))) (μ : T.Eigenvalues) :
    (⨆ a, (A a).map (T.eigenspace (a : K)).subtype).comap (T.eigenspace (μ : K)).subtype = A μ :=
  congrFun ((T.invtSubmoduleOrderIsoEigenspaces hT).apply_symm_apply A) μ

end MathlibExtTest.LinearAlgebra.Eigenspace.InvariantSubspaceLattice
