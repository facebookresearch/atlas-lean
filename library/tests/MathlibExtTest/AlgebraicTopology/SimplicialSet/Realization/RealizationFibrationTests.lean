/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.KanHomotopyFiber

/-!
# Tests for realization fibrations and their homotopy fibres

The identity is a realization fibration. The fibres of identities and of maps from Kan complexes to
a point have the homotopy type of the homotopy fibres of their realizations. The inclusion of a
vertex in an edge is not a realization fibration.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra SSet Opposite
open SSet.modelCategoryQuillen

universe u

/-- The identity is a realization fibration. -/
example (X : SSet.{u}) : IsRealizationFibration (𝟙 X) := isRealizationFibration_of_fibration (𝟙 X)

/-- The fibre of the identity over a vertex has the homotopy type of the space of paths ending at
this vertex. -/
example (X : SSet.{u}) (y : X _⦋0⦌) : FiberComparison (𝟙 X) y :=
  fiberComparison_of_fibration (𝟙 X) y

/-- The fibre of a map from a Kan complex to a point has the homotopy type of the homotopy fibre. -/
example (X : SSet.{u}) [Fibration (stdSimplex.isTerminalObj₀.from X)] (y : (Δ[0] : SSet.{u}) _⦋0⦌) :
    FiberComparison (stdSimplex.isTerminalObj₀.from X) y :=
  fiberComparison _ (isRealizationFibration_of_fibration _) y

/-- The inclusion of a vertex in an edge is not a realization fibration. -/
example : ¬ IsRealizationFibration
    (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  intro h
  let v (c : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] := yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm c)
  obtain ⟨e, -⟩ := h 1 (𝟙 _) (v 1)
  -- The part over the edge has a point, so the part over the other vertex would have one.
  let x : (pullback (v 0) (𝟙 Δ[1]) : SSet.{u}) _⦋0⦌ :=
    yonedaEquiv (pullback.lift (𝟙 Δ[0]) (v 0) (by simp))
  obtain ⟨⟨n⟩, σ, -, -⟩ := Realization.exists_point (e.symm (Realization.point x default))
  have h1 := congr($(pullback.condition (f := v 0) (g := v 1 ≫ 𝟙 Δ[1])).app _ σ)
  have h2 : (0 : Fin 2) = 1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ => z 0) h1
  exact absurd h2 (by decide)
