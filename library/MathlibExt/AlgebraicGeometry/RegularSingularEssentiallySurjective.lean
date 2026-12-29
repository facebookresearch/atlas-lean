/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularConnections
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.RationalFrame
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.SolutionSheaf

/-!
# Local systems on the punctured line come from regular singular connections

Let `S ⊆ ℂ` be finite. Every local system of `r`-dimensional complex vector spaces on `ℂ \ S` is
isomorphic to the sheaf of holomorphic solutions of `u' = A u` for an `r × r` matrix `A` of rational
functions with poles in `S` whose connection is regular singular at every point of `ℂ` and at
infinity (`regular_singular_essentially_surjective`).

Source: Deligne, *Équations différentielles à points singuliers réguliers*,
Lecture Notes in Mathematics 163 (1970), Chapter II §5.
-/

public section

namespace WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted

open CategoryTheory
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

/-- Every rank-r complex local system on the actual punctured line comes
from a rational matrix connection regular singular at all boundary points,
including infinity. The open coordinate ring is a localization of ℂ[t],
so its finite projective bundles are free and a matrix presentation exists. -/
theorem regular_singular_essentially_surjective
    (δ : RationalDerivative) (S : Finset ℂ) (r : ℕ)
    (L : TopCat.Sheaf (ModuleCat.{0} ℂ) (puncturedLine S))
    (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S,
      Module.finrank ℂ (L.presheaf.stalk z) = r) :
    ∃ A : Matrix (Fin r) (Fin r) RationalFunctions, ∃ hA : PolesWithin S A,
      (∀ a, RegularSingularAt δ A a) ∧
        RegularSingularAtInfinity δ A ∧ Nonempty (solutionSheaf S A hA ≅ L) := by
  obtain ⟨A, hA, hreg, hinf, ψ, hbij, hψ⟩ := exists_rational_frame δ hL hrank
  exact ⟨A, hA, hreg, hinf, nonempty_iso_of_frame hA hψ hbij⟩

end WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted
