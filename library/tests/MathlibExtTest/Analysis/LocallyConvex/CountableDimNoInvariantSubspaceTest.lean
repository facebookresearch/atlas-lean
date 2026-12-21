/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Dimension.Finite
import MathlibExt.Analysis.LocallyConvex.CountableDimNoInvariantSubspace

/-!
# Clients and boundary examples for the invariant-subspace existence theorem
-/

private theorem exists_nonzero_mem_only_top_of_isClosed_of_invariant :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X) (_ : UniformSpace X),
      ∃ T : X →L[ℂ] X, ∃ x : X, x ≠ 0 ∧
        ∀ M : Submodule ℂ X, x ∈ M → IsClosed (M : Set X) →
          (∀ y ∈ M, T y ∈ M) → M = ⊤ := by
  obtain ⟨X, hAdd, hModule, hUniform, _, _, _, _, _, hRank, T, hT⟩ :=
    LocallyConvexSpace.exists_complete_countableDim_noInvariantSubspaces
  obtain ⟨x, hx⟩ := rank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.rank ℂ X from hRank.symm ▸ Cardinal.aleph0_pos)
  refine ⟨X, hAdd, hModule, hUniform, T, x, hx, fun M hxM hClosed hInvariant => ?_⟩
  rcases hT M hClosed hInvariant with hBot | hTop
  · exact (hx ((Submodule.mem_bot ℂ).mp (hBot ▸ hxM))).elim
  · exact hTop

-- Standalone boundary example for the operator quantifier: the identity on ℂ × ℂ has
-- a closed invariant subspace that is nonzero and proper.
private theorem id_has_nontrivial_closed_invariant_subspace :
    ∃ M : Submodule ℂ (ℂ × ℂ), M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsClosed (M : Set (ℂ × ℂ)) ∧
      ∀ x ∈ M, ContinuousLinearMap.id ℂ (ℂ × ℂ) x ∈ M := by
  let f := ContinuousLinearMap.fst ℂ ℂ ℂ
  refine ⟨f.ker, ?_, ?_, f.isClosed_ker, fun x hx => hx⟩
  · intro h
    have hx : (0, 1) ∈ f.ker := rfl
    have hz := (Submodule.mem_bot ℂ).mp (h ▸ hx)
    exact one_ne_zero (congrArg Prod.snd hz)
  · intro h
    have hx : (1, 0) ∈ f.ker := h.symm ▸ Submodule.mem_top
    exact one_ne_zero (show (1 : ℂ) = 0 from hx)
