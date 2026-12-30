/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.LastPart

/-!
# Tests for the part of a simplicial set over the last vertex of an edge

In the edge itself, the extensions of a simplex over the first vertex by vertices over the last
vertex have contractible realization, and the last vertex includes by an equivalence. For a point
mapped to the first vertex, no simplex has such an extension.
-/

open CategoryTheory Limits Simplicial SSet Opposite
open SSet.Connection SSet.OrdinalSum

universe u

/-- The extensions of a simplex of an edge over the first vertex by vertices over the last vertex
have contractible realization. -/
theorem contractibleSpace_extensions_edge {n : ℕ} (x : (Δ[1] : SSet.{u}) _⦋n⦌)
    (hx : ∀ j, vert (𝟙 _) x j ≠ 1) :
    ContractibleSpace (toTop.obj (extensions (𝟙 (Δ[1] : SSet.{u})) x)) := by
  have hx' (j : Fin (n + 1)) : x j = 0 :=
    (Fin.exists_fin_two.mp ⟨x j, rfl⟩).elim id fun h => absurd h (hx j)
  let f := stdSimplex.isTerminalObj₀.from (extensions (𝟙 (Δ[1] : SSet.{u})) x)
  have : ∀ k, IsIso (f.app k) := by
    rintro ⟨⟨k⟩⟩
    rw [isIso_iff_bijective]
    constructor
    · intro z z' _
      refine Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_)
      rcases sum_cases j with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact (congrArg (fun y : (Δ[1] : SSet.{u}) _⦋n⦌ => y a) z.2.1).trans
          (congrArg (fun y : (Δ[1] : SSet.{u}) _⦋n⦌ => y a) z'.2.1).symm
      · exact (z.2.2 b).trans (z'.2.2 b).symm
    · intro y
      have h (i : Fin (n + 1)) (j : Fin (k + 1)) :
          SimplexCategory.const ⦋n⦌ ⦋1⦌ 0 i ≤ SimplexCategory.const ⦋k⦌ ⦋1⦌ 1 j := Fin.zero_le _
      let θ : ⦋n + 1 + k⦌ ⟶ ⦋1⦌ := glue _ _ h
      refine ⟨⟨stdSimplex.objEquiv.symm θ, SSet.stdSimplex.ext _ _ fun j => ?_, fun j => ?_⟩,
        SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _⟩
      · exact (glue_inl _ _ h j).trans (hx' j).symm
      · exact glue_inr _ _ h j
  have := NatIso.isIso_of_isIso_app f
  exact (RealizationEquiv.of_isIso f).contractibleSpace

/-- The last vertex of an edge includes in the edge by an equivalence. -/
example : RealizationEquiv (lastPart (𝟙 (Δ[1] : SSet.{u}))).ι :=
  realizationEquiv_lastPart _ fun _ x hx => contractibleSpace_extensions_edge x hx

/-- A point over the first vertex of an edge has no extension by vertices over the last vertex. -/
example {n k : ℕ} (x : (Δ[0] : SSet.{u}) _⦋n⦌) : IsEmpty ((extensions
    (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) x) _⦋k⦌) :=
  ⟨fun z => absurd (show (0 : Fin 2) = 1 from z.2.2 0) (by decide)⟩
