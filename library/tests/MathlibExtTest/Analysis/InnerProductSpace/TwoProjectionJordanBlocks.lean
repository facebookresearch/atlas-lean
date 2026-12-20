/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.TwoProjectionJordanBlocks
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Module.Submodule.EqLocus

open Module Submodule
open scoped InnerProductSpace

namespace MathlibExtTest.Analysis.InnerProductSpace.TwoProjectionJordanBlocks

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

-- Noncommuting pairs cannot be decomposed entirely into lines. Extract a plane on which
-- both projections have rank one, rather than assuming the projections have a common eigenbasis.
example (P Q : Submodule ℂ V)
    (hne : P.starProjection.toLinearMap.comp Q.starProjection.toLinearMap ≠
      Q.starProjection.toLinearMap.comp P.starProjection.toLinearMap) :
    ∃ W : Submodule ℂ V, finrank ℂ W = 2 ∧ W.map P.starProjection.toLinearMap ≤ W ∧
      W.map Q.starProjection.toLinearMap ≤ W ∧ finrank ℂ (W.map P.starProjection.toLinearMap) = 1 ∧
      finrank ℂ (W.map Q.starProjection.toLinearMap) = 1 := by
  obtain ⟨s, hs, _, blocks⟩ := P.exists_orthogonal_blocks_two_starProjections Q
  let p := P.starProjection.toLinearMap
  let q := Q.starProjection.toLinearMap
  by_contra h
  apply hne
  apply LinearMap.eqLocus_eq_top.mp
  rw [eq_top_iff, ← hs]
  apply sSup_le
  intro W hW
  obtain ⟨hd, hp, hq, hr⟩ := blocks W hW
  rcases hd with h1 | h2
  · let u := p.restrict (fun x (hx : x ∈ W) => hp ⟨x, hx, rfl⟩)
    obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h1 u
    have hscalar (v : V) (hv : v ∈ W) : p v = c • v :=
      congrArg Subtype.val (DFunLike.congr_fun hc (⟨v, hv⟩ : W))
    intro v hv
    change p (q v) = q (p v)
    rw [hscalar (q v) (hq ⟨v, hv, rfl⟩), hscalar v hv, map_smul]
  · exact False.elim (h ⟨W, h2, hp, hq, hr h2⟩)

-- With the zero projection, its image cannot have rank one: the decomposition uses only lines.
example (Q : Submodule ℂ V) :
    ∃ s : Finset (Submodule ℂ V), sSup (s : Set (Submodule ℂ V)) = ⊤ ∧
      (s : Set (Submodule ℂ V)).Pairwise (· ⟂ ·) ∧ ∀ W ∈ s, finrank ℂ W = 1 := by
  obtain ⟨s, hs, ho, hb⟩ := (⊥ : Submodule ℂ V).exists_orthogonal_blocks_two_starProjections Q
  refine ⟨s, hs, ho, fun W hW => ?_⟩
  rcases (hb W hW).1 with h | h
  · exact h
  · have hbad := ((hb W hW).2.2.2 h).1
    rw [Submodule.starProjection_bot] at hbad
    change finrank ℂ (W.map (0 : V →ₗ[ℂ] V)) = 1 at hbad
    rw [Submodule.map_zero, finrank_bot] at hbad
    exact False.elim (Nat.zero_ne_one hbad)

end MathlibExtTest.Analysis.InnerProductSpace.TwoProjectionJordanBlocks
