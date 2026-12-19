/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.KernelRangeComplement

namespace MathlibExtTest.LinearAlgebra.KernelRangeComplement

open LinearMap

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

-- A trivial intersection suffices for a decomposition of every vector.
example (T : V →ₗ[K] V) (h : ker T ⊓ range T = ⊥) (x : V) :
    ∃ u ∈ ker T, ∃ v ∈ range T, u + v = x := by
  have htop : ker T ⊔ range T = ⊤ := (T.ker_range_isCompl_tfae.out 3 2).mp h
  exact Submodule.mem_sup.mp (htop.ge (Submodule.mem_top : x ∈ ⊤))

-- Conversely, spanning rules out nonzero vectors in both subspaces.
example (T : V →ₗ[K] V) (h : ker T ⊔ range T = ⊤) {x : V} (hx : x ∈ ker T) (hy : x ∈ range T) :
    x = 0 := by
  have hbot : ker T ⊓ range T = ⊥ := (T.ker_range_isCompl_tfae.out 2 3).mp h
  have hmem : x ∈ ker T ⊓ range T := ⟨hx, hy⟩
  rwa [hbot, Submodule.mem_bot] at hmem

end MathlibExtTest.LinearAlgebra.KernelRangeComplement
