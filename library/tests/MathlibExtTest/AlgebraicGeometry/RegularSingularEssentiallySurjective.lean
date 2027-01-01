/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.LocalSystems

/-!
# Local systems from regular singular connections: checks

The hypotheses hold for the constant sheaf with fibre `ℂ^r`, whose stalks have dimension `r`, so it
is the solution sheaf of a regular singular connection.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.RegularSingularEssentiallySurjective

open CategoryTheory TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal
open WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted

/-- The constant sheaf on `ℂ \ S` with fibre `ℂ^r`. -/
abbrev constant (S : Finset ℂ) (r : ℕ) : TopCat.Sheaf (ModuleCat.{0} ℂ) (puncturedLine S) :=
  (constantSheaf (Opens.grothendieckTopology (puncturedLine S)) (ModuleCat.{0} ℂ)).obj
    (ModuleCat.of ℂ (Fin r → ℂ))

/-- Its stalks have dimension `r`. -/
theorem finrank_stalk_constant (S : Finset ℂ) (r : ℕ) (x : puncturedLine S) :
    Module.finrank ℂ ((constant S r).presheaf.stalk x) = r := by
  have hS : IsOpen {z : ℂ | z ∉ S} := S.finite_toSet.isClosed.isOpen_compl
  have : LocallyConnectedSpace (puncturedLine S) := hS.locallyConnectedSpace
  exact (finrank_stalk_constantSheaf x).trans (Module.finrank_fin_fun ℂ)

example (δ : RationalDerivative) (S : Finset ℂ) (r : ℕ) :
    ∃ A : Matrix (Fin r) (Fin r) RationalFunctions, ∃ hA : PolesWithin S A,
      (∀ a, RegularSingularAt δ A a) ∧ RegularSingularAtInfinity δ A ∧
        Nonempty (solutionSheaf S A hA ≅ constant S r) :=
  regular_singular_essentially_surjective δ S r _ (isFiniteRankLocalSystem_constantSheaf ℂ _ _)
    (finrank_stalk_constant S r)

end MathlibExtTest.AlgebraicGeometry.RegularSingularEssentiallySurjective
