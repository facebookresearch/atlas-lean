/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.ComplexPointsCompact
public import MathlibExt.AlgebraicGeometry.BettiKunneth.ComplexPointsTopology
public import MathlibExt.AlgebraicGeometry.BettiMotiveRealization

/-!
# The Künneth isomorphism in the Betti cohomology of smooth projective varieties

For smooth projective complex varieties `X` and `Y`, the map `kunnethMap X Y n` of
`MathlibExt.AlgebraicGeometry.BettiMotiveRealization` goes from the sum of the
`Hⁱ(X(ℂ); ℚ) ⊗ Hⁿ⁻ⁱ(Y(ℂ); ℚ)` for `0 ≤ i ≤ 2 dim X` to `Hⁿ((X × Y)(ℂ); ℚ)`, and sends `a ⊗ b` to
the cup product of the inverse images of `a` and `b` under the two projections. It is bijective for
every integer `n` (`WantedExt.AlgebraicGeometry.ChowBettiRealizationWanted.kunneth_bijective`).

## Outline of the proof

The cohomology in question is that of the constant sheaf on the complex points with their analytic
topology, so the statement is about sheaves of rational vector spaces.

* The complex points of a proper complex scheme are compact and Hausdorff, by the valuative
  criterion (`BettiKunneth.ComplexPointsCompact`).
* The complex points of a smooth scheme of relative dimension `d` have local coordinates in
  `ℝ ^ (2 * d)` (`BettiKunneth.ComplexPointsTopology`), so when they are compact and Hausdorff no
  sheaf on them has cohomology above degree `2 * d` (`BettiKunneth.CohomologicalDimension`).
* For a sheaf `F` on `Y(ℂ)`, products define an edge map from `Hⁿ(X(ℂ)) ⊗ Γ(Y(ℂ), F)` to the
  cohomology of the inverse image of `F` on the product. It is bijective for sheaves supported at
  one point (`BettiKunneth.SkyscraperCoefficients`), and then for injective sheaves by compactness
  (`BettiKunneth.InjectiveCoefficients`).
* The total pairing goes from the sum over `i` of the `Hⁱ(X(ℂ)) ⊗ Hⁿ⁻ⁱ(Y(ℂ), F)` to the
  cohomology in degree `n` of the inverse image of `F` on the product. The five lemma in the
  derived category gives its bijectivity for every sheaf `F` and every integer `n`
  (`BettiKunneth.DerivedComparison`, `BettiKunneth.AbstractKunneth`). The Künneth isomorphism is the
  total pairing for the constant sheaf (`BettiKunneth.TopologicalKunneth`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiMotiveRealization

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification BettiRealization BettiFunctoriality
open ConstructibleComplexes
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

/-- The cup product, with the degree of the product given by any equal integer. -/
private theorem cohomologyCast_cup {Z : TopCat.{0}} {i j n : ℤ} (h : i + j = n) (x : Cohomology Z i)
    (y : Cohomology Z j) :
    cohomologyCast h (cup Z x y) = ShiftedHom.comp x y ((add_comm j i).trans h) := by
  subst h
  rfl

/-- The Künneth map sends `a ⊗ b`, placed at the index `i`, to the cup product of the inverse images
of `a` and `b` under the two projections. -/
theorem kunnethMap_single (X Y : SmoothObject) (n : ℤ) (i : Fin (2 * X.dimension + 1))
    (a : Cohomology (space X.scheme) ((i : ℕ) : ℤ))
    (b : Cohomology (space Y.scheme) (n - ((i : ℕ) : ℤ))) :
    kunnethMap X Y n (Pi.single i (a ⊗ₜ b)) =
      ShiftedHom.comp (cohomologyPullback (spaceMap (firstProjection X Y)) _ a)
        (cohomologyPullback (spaceMap (secondProjection X Y)) _ b) (sub_add_cancel n _) :=
  (BettiKunneth.sum_comp_proj_single
    (fun j : Fin (2 * X.dimension + 1) => cohomologyCast (by omega))
    (fun j => crossProduct X Y ((j : ℕ) : ℤ) (n - ((j : ℕ) : ℤ))) i (a ⊗ₜ b)).trans
      (cohomologyCast_cup _ _ _)

end MathlibExt.AlgebraicGeometry.BettiMotiveRealization

namespace WantedExt.AlgebraicGeometry.ChowBettiRealizationWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification BettiMotiveRealization BettiFunctoriality
open ConstructibleComplexes

attribute [local instance] HasDerivedCategory.standard

/-- The actual finite tensor/cup/pullback map realizes the Künneth isomorphism
on pure-dimensional smooth projective complex schemes. -/
theorem kunneth_bijective (X Y : SmoothObject) (n : ℤ) :
    Function.Bijective (kunnethMap X Y n) := by
  have : IsProper (product X Y).hom :=
    inferInstanceAs (IsProper (pullback.fst X.scheme.hom Y.scheme.hom ≫ X.scheme.hom))
  have : CompactSpace (space (product X Y)) := BettiKunneth.compactSpace_of_isProper _
  have : T2Space (space (product X Y)) := BettiKunneth.t2Space_of_isSeparated _
  have : CompactSpace (space X.scheme) := BettiKunneth.compactSpace_of_isProper _
  have : T2Space (space X.scheme) := BettiKunneth.t2Space_of_isSeparated _
  have : CompactSpace (space Y.scheme) := BettiKunneth.compactSpace_of_isProper _
  have : T2Space (space Y.scheme) := BettiKunneth.t2Space_of_isSeparated _
  have h : BettiKunneth.HasFibreSections (spaceMap (firstProjection X Y))
      (spaceMap (secondProjection X Y)) := BettiKunneth.hasFibreSections X Y
  have hd : BettiKunneth.NoCohAbove (rationalConstantSheaf (space X.scheme)) (2 * X.dimension) :=
    BettiKunneth.noCohAbove_of_local_coordinates
      (BettiKunneth.exists_local_coordinates X.scheme X.dimension) _
  exact h.bijective_of_eq hd n
    (rfl : BettiKunneth.LinearAbelian.of (CoefficientSheaf ℚ (space X.scheme)) = _)
    (rfl : BettiKunneth.LinearAbelian.of (CoefficientSheaf ℚ (space Y.scheme)) = _)
    (rfl : BettiKunneth.LinearAbelian.of (CoefficientSheaf ℚ (space (product X Y))) = _)
    (A₁ := rationalConstantSheaf (space X.scheme))
    (A₂ := rationalConstantSheaf (space Y.scheme))
    (A := rationalConstantSheaf (space (product X Y))) HEq.rfl HEq.rfl HEq.rfl
    (P₁ := ConstructibleComplexes.pullback ℚ (spaceMap (firstProjection X Y)))
    (P₂ := ConstructibleComplexes.pullback ℚ (spaceMap (secondProjection X Y))) HEq.rfl HEq.rfl
    (u₁ := (constantPullbackIso (spaceMap (firstProjection X Y))).app (ModuleCat.of ℚ ℚ))
    (u₂ := (constantPullbackIso (spaceMap (secondProjection X Y))).app (ModuleCat.of ℚ ℚ))
    HEq.rfl HEq.rfl
    (G₁ := derivedPullback ℚ (spaceMap (firstProjection X Y)))
    (G₂ := derivedPullback ℚ (spaceMap (secondProjection X Y))) rfl rfl HEq.rfl HEq.rfl
    (v₁ := unitInverseImageIso (spaceMap (firstProjection X Y)))
    (v₂ := unitInverseImageIso (spaceMap (secondProjection X Y))) HEq.rfl HEq.rfl
    (kunnethMap X Y n) (kunnethMap_single X Y n)

end WantedExt.AlgebraicGeometry.ChowBettiRealizationWanted
