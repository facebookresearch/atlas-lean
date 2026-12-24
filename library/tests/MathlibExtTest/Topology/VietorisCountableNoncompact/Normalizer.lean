/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.VietorisCountableNoncompact.Normalizer

/-!
# Tests of small normal subgroups
-/

open Set Topology VietorisSubgroups

/-- A countable set of nonidentity elements can be avoided simultaneously. -/
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    (x : ℕ → G) (hx : ∀ i, x i ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ IsCompact (N : Set G) ∧ ∀ i, x i ∉ N := by
  obtain ⟨N, hn, h, V, -, hv, he⟩ := exists_normal_subgroup (fun i ↦ ({x i} : Set G)ᶜ)
    (fun i ↦ isClosed_singleton.isOpen_compl.mem_nhds (hx i).symm)
  refine ⟨N, hn, ?_, fun i hi ↦ h i hi rfl⟩
  rw [he]
  exact (hv 0).1.of_isClosed_subset (isClosed_iInter fun i ↦ (hv i).1.isClosed)
    (iInter_subset _ 0)
