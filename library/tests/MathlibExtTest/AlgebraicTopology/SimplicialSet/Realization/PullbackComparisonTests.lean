/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.PullbackComparison
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.PartsEquiv

/-!
# Tests for pullbacks of realization fibrations and homotopy pullbacks

The pullback of a Kan fibration has the homotopy type of the homotopy pullback of the realizations,
and the homotopy pullback of the identity and a map has the homotopy type of the source of this map.
The two vertices of an edge show that some hypothesis on the maps is needed: their pullback is empty
and the homotopy pullback of their realizations is not. An isomorphism is an equivalence over every
simplex of a base.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra SSet Opposite
open SSet.modelCategoryQuillen

universe u

variable {A B E : SSet.{u}}

/-- The realization of the pullback of a Kan fibration and a map has the homotopy type of the
homotopy pullback of their realizations. -/
example (p : E ⟶ B) [Fibration p] (g : A ⟶ B) :
    Nonempty (ContinuousMap.HomotopyEquiv (toTop.obj (pullback p g))
      (TopCat.homotopyPullback (toTop.map p) (toTop.map g))) := by
  obtain ⟨e, -⟩ :=
    (isRealizationFibration_of_fibration p).exists_homotopyEquiv_homotopyPullback g
  exact ⟨e⟩

/-- The homotopy pullback of the identity and a map has the homotopy type of the source of this
map. -/
example (g : A ⟶ B) : Nonempty (ContinuousMap.HomotopyEquiv (toTop.obj A)
    (TopCat.homotopyPullback (toTop.map (𝟙 B)) (toTop.map g))) := by
  obtain ⟨e, -⟩ :=
    (isRealizationFibration_of_fibration (𝟙 B)).exists_homotopyEquiv_homotopyPullback g
  exact ⟨(TopCat.homeoOfIso (toTop.mapIso
    (asIso (pullback.snd (𝟙 B) g)))).symm.toHomotopyEquiv.trans e⟩

/-- The inclusion of a vertex in an edge. -/
abbrev vertexOfEdge (c : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm c)

/-- The realization of the pullback of the two vertices of an edge is not homotopy equivalent to the
homotopy pullback of their realizations: the first is empty, and the second contains a path between
the vertices. -/
example : IsEmpty (ContinuousMap.HomotopyEquiv
    (toTop.obj (pullback (vertexOfEdge.{u} 0) (vertexOfEdge 1)))
    (TopCat.homotopyPullback (toTop.map (vertexOfEdge.{u} 0)) (toTop.map (vertexOfEdge 1)))) := by
  refine ⟨fun e => ?_⟩
  let x : toTop.obj (Δ[0] : SSet.{u}) := Realization.point (SSet.yonedaEquiv (𝟙 _)) default
  -- A path between the images of the two vertices gives a point of the homotopy pullback.
  obtain ⟨γ⟩ := PathConnectedSpace.joined (toTop.map (vertexOfEdge.{u} 0) x)
    (toTop.map (vertexOfEdge 1) x)
  let W : TopCat.{u} := .of PUnit
  let w : TopCat.homotopyPullback (toTop.map (vertexOfEdge.{u} 0)) (toTop.map (vertexOfEdge 1)) :=
    TopCat.homotopyPullbackLift (W := W) _ _ (TopCat.const x) (TopCat.const x)
      (TopCat.const (γ.toContinuousMap.comp (.ofClass TopCat.I.homeomorph)))
      (fun _ => γ.source) (fun _ => γ.target) PUnit.unit
  -- A point of the realization of the pullback gives a simplex over both vertices.
  obtain ⟨⟨n⟩, σ, -, -⟩ := Realization.exists_point (e.symm w)
  have h1 := congr($(pullback.condition (f := vertexOfEdge.{u} 0) (g := vertexOfEdge 1)).app _ σ)
  have h2 : (0 : Fin 2) = 1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ => z 0) h1
  exact absurd h2 (by decide)

/-- An isomorphism is an equivalence over every simplex of a base, and so realizes to a homotopy
equivalence. -/
example (c : A ⟶ E) [IsIso c] (r : E ⟶ B) : RealizationEquiv c :=
  realizationEquiv_of_parts c r fun _ _ => .of_isIso _
