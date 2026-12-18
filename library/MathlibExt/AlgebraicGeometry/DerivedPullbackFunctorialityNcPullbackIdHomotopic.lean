/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityNcPullbackCompHomotopic

/-!
# The global NC pullback along the identity

Pullback along the identity of a prestack is homotopic to the identity. The identity transformation
is a lift of the identity, and the pullback it defines is the identity of the limit; any two lifts
give homotopic pullbacks (`ncPullbackOf_homotopic`).
-/

namespace WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedAffineFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

universe u

variable {k : Type u} [CommRing k]

section NC

variable {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q} {p : ℕ}
  {NC : NegativeCyclicDiagram D.functor (p : ℤ)}

/-- Pullback along the identity is homotopic to the identity. -/
public theorem ncPullback_id_homotopic {X : Prestack k} (G : GlobalNCModel D p NC X) :
    Nonempty (Homotopy (ncPullback (𝟙 X) G G) (𝟙 (ncComplex G))) := by
  let ℓ₀ : reindex (𝟙 X) ⋙ G.closed.diagram ⟶ G.closed.diagram := 𝟙 G.closed.diagram
  have hlift : IsNCPullbackLift (𝟙 X) G G ℓ₀ := Category.comp_id _
  have hid : ncPullbackOf (𝟙 X) G G ℓ₀ = 𝟙 (ncComplex G) := by
    apply limit.hom_ext
    intro j
    exact (limit.lift_π _ j).trans (Category.id_comp _).symm
  obtain ⟨h⟩ := ncPullbackOf_homotopic (𝟙 X) G G (ncPullbackLift_spec (𝟙 X) G G) hlift
  rw [hid] at h
  exact ⟨h⟩

end NC

end WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted
