/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Basis.RankOneIdempotents
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Projection

open Module

namespace MathlibExtTest.LinearAlgebra.Basis.RankOneIdempotents

-- Every projection in this single basis of End(V) splits V into its 1- and 0-eigenspaces.
example (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    ∃ B : Basis (Fin (finrank K V) × Fin (finrank K V)) K (End K V), ∀ i,
      IsCompl ((B i).eigenspace 1) ((B i).eigenspace 0) := by
  obtain ⟨B, hB⟩ := End.exists_basis_rank_one_idempotents K V
  refine ⟨B, fun i ↦ ?_⟩
  have hp := (hB i).1
  have h₁ : (B i).eigenspace 1 = (B i).range := by
    ext x
    rw [End.mem_eigenspace_iff, one_smul, LinearMap.IsIdempotentElem.mem_range_iff hp]
  rw [h₁, End.eigenspace_zero]
  exact LinearMap.IsIdempotentElem.isCompl hp

-- In dimension zero there are no indices and hence no rank-one map is asserted to exist.
example (K : Type*) [Field K] : Nonempty (Basis (Fin 0 × Fin 0) K (End K (Fin 0 → K))) := by
  obtain ⟨B, _⟩ := End.exists_basis_rank_one_idempotents K (Fin 0 → K)
  simpa using (show Nonempty _ from ⟨B⟩ : Nonempty (Basis _ K (End K (Fin 0 → K))))

end MathlibExtTest.LinearAlgebra.Basis.RankOneIdempotents
