/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocalIdentityConnectedGroupKourovka2Problem48
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Consequences of the counterexample to Kourovka Problem 2.48
-/

open MathlibExt.GroupTheory.LocalIdentityConnectedGroupKourovka2Problem48Wanted

example : ¬ localIdentityIsGlobal := localIdentityIsGlobal_refuted

-- The counterexample is not commutative: in a connected commutative group, `x ↦ x ^ 4` is a
-- homomorphism, so its kernel is an open subgroup.
example : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsTopologicalGroup G ∧
    ConnectedSpace G ∧ ∃ x y : G, x * y ≠ y * x := by
  obtain ⟨G, _, _, _, _, _, ⟨U, hU, h1⟩, g, hg⟩ :=
    exists_pathConnectedSpace_pow_four_eq_one_nhds_one
  refine ⟨G, _, _, inferInstance, inferInstance, ?_⟩
  by_contra! hcomm
  let H : Subgroup G :=
    { carrier := {x | x ^ 4 = 1}
      one_mem' := one_pow 4
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [(show Commute a b from hcomm a b).mul_pow, ha, hb, one_mul]
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [inv_pow, ha, inv_one] }
  have hH : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (Filter.mem_of_superset hU h1)
  have huniv := IsClopen.eq_univ ⟨H.isClosed_of_isOpen hH, hH⟩ ⟨1, H.one_mem⟩
  exact hg (huniv ▸ Set.mem_univ g : g ∈ (H : Set G))
