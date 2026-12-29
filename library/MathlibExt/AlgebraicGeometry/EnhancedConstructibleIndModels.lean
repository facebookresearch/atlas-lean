/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EnhancedStableCoefficientModels
public import MathlibExt.AlgebraicGeometry.RealSubanalyticConstructibleModels
public import MathlibExt.AlgebraicGeometry.OrdinaryIndDerivedModels
public import MathlibExt.AlgebraicGeometry.EnhancedSheafHomModels
public import MathlibExt.AlgebraicGeometry.SubanalyticIndDistributionModels
public import MathlibExt.AlgebraicGeometry.BorderedRealConstructibleModels

/-!
# Actual bordered and enhanced R-constructibility

The ordinary source is the actual M times R. Its actual ordinary Rj!
must be constructible on M times the compactified real line, including
both reciprocal boundary charts and local finiteness at infinity.
Bordered Ind realization is this ordinary Rj!, followed by the prescribed
ordinary iota embedding on the compactification. Enhanced constructibility
is precisely local stabilization by the actual closed-half-line Ind colimit
and the original real convolution formula, on every relatively compact
subanalytic U.

Source: DK1311.2374v2 Definitions4.9.1,4.9.2, diagram after Corollary3.2.10;
Mathlib56a005 native filtered colimits, iota, proper image and Q, Apache2.0.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.EnhancedConstructibleIndModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits TopologicalSpace
open CompactSupportIndSheaves IndSheafCoefficientModels BoundedIndOperationSources
open EnhancedIndQuotientModels BorderedIndDerivedModels EnhancedConvolutionModels
open EnhancedStableCoefficientModels EnhancedSheafHomModels
open RealSubanalyticConstructibleModels OrdinaryIndDerivedModels SubanalyticIndDistributionModels
open BorderedRealSpaceModels BorderedRealTimeModels BorderedGraphKernelModels
open MathlibExt.CategoryTheory.NativeRingedAdjointImageModels

variable [∀ Z : TopCat.{0}, HasSheafify (Opens.grothendieckTopology Z) (ModuleCat.{0} ℂ)]
  (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
  [ChartedSpace (TemperedDistributionSectionModels.ComplexCoordinates n) M]

abbrev RealInterior := TopCat.of (M × ℝ)

variable [CompactSheafSource ℂ (TopCat.of M)]
  [CompactSheafSource ℂ (enhancedSpace (TopCat.of M)).ambient]
  [CompactSheafSource ℂ (boundarySpace (enhancedSpace (TopCat.of M)))]

local instance constructibleIndPreadditive (X : TopCat.{0}) [CompactSheafSource ℂ X] :
    Preadditive (IndSheaf ℂ X) := Abelian.toPreadditive
local instance constructibleOrdinaryPreadditive (X : TopCat.{0}) :
    Preadditive (OrdinarySheaf ℂ X) := Abelian.toPreadditive
attribute [local instance] HasDerivedCategory.standard

variable [(BorderedRealConstructibleModels.ordinaryCompactifiedExtension M).Additive]
  (OrdinaryExtensionExact : ExactImageSource
    (BorderedRealConstructibleModels.ordinaryCompactifiedExtension M))
  (OrdinaryExtensionBounded :
    BorderedRealConstructibleModels.BoundedOrdinaryCompactifiedExtensionSource
      M OrdinaryExtensionExact)
  (Iota : OrdinaryIndSource ℂ (enhancedSpace (TopCat.of M)).ambient)
  [(ordinaryToInd ℂ (enhancedSpace (TopCat.of M)).ambient Iota).Additive]
  (IotaExact : ExactImageSource (ordinaryToInd ℂ (enhancedSpace (TopCat.of M)).ambient Iota))
  (IotaBounded : BoundedIotaSource ℂ (enhancedSpace (TopCat.of M)).ambient Iota IotaExact)

/-- The functor $F \mapsto \iota(Rj_! F)$ from the bounded derived category of sheaves of
$\mathbb{C}$-vector spaces on $M \times \mathbb{R}$ to that of ind-sheaves on
$M \times [-\infty, +\infty]$, for a topological space $M$ and a given abelian structure on these
ind-sheaves. A complex is first extended by zero along the inclusion
$j : M \times \mathbb{R} \to M \times [-\infty, +\infty]$. The result is then embedded in
ind-sheaves by $\iota$, which sends a sheaf $G$ on $M \times [-\infty, +\infty]$ to the functor
$\mathrm{Hom}(-, G)$ on compactly supported sheaves. It is assumed that $\mathrm{Hom}(-, G)$ is an
ind-object for every $G$, and that $j_!$ and $\iota$ are additive, preserve quasi-isomorphisms and
preserve boundedness of the cohomology.

In the source the embedding takes values in a quotient of the target here, the derived category of
ind-sheaves on the bordered space
$M \times \mathbb{R}_\infty = (M \times \mathbb{R}, M \times [-\infty, +\infty])$; it is this
functor followed by the quotient functor.

Source: [A. D'Agnolo and M. Kashiwara, *Riemann-Hilbert correspondence for holonomic D-modules*
(the diagram after Corollary 3.2.10)][dagnolo2015riemann]. -/
def ordinaryBorderedRealization :
    BoundedOrdinary ℂ (RealInterior M) ⥤
      BoundedIndDerived ℂ (enhancedSpace (TopCat.of M)).ambient :=
  BorderedRealConstructibleModels.boundedOrdinaryCompactifiedExtension
      M OrdinaryExtensionExact OrdinaryExtensionBounded ⋙
    boundedIota ℂ (enhancedSpace (TopCat.of M)).ambient Iota IotaExact IotaBounded

variable (B : ProperSource ℂ (boundaryInclusion (enhancedSpace (TopCat.of M))))
  (P : InverseSource ℂ (baseProjection (TopCat.of M)))
  (R : EnhancedRepresentativeSource ℂ (TopCat.of M) B P)
  (Tensor : TensorSource ℂ (enhancedSpace (TopCat.of M)).ambient)
  (Closed : ClosedHalfLineDiagramSource (TopCat.of M))
  (StableIota : OrdinaryIndSource ℂ (enhancedSpace (TopCat.of M)).ambient)
  (Colimit : StableColimitSource (TopCat.of M) Closed StableIota)
  (C : CompactOpenCoefficientSource n M)

structure ConstructibleSingleSource : Prop where
  stableBounded : IsBounded ℂ (enhancedSpace (TopCat.of M)).ambient
    ((DerivedCategory.singleFunctor (IndSheaf ℂ (enhancedSpace (TopCat.of M)).ambient) 0).obj
      (stableIndCoefficient (TopCat.of M) Closed StableIota Colimit))
  probeBounded : ∀ U : RelativelyCompactSubanalyticOpen n M,
    IsBounded ℂ (TopCat.of M)
      ((DerivedCategory.singleFunctor (IndSheaf ℂ (TopCat.of M)) 0).obj (openProbe n M C U))

variable (S : ConstructibleSingleSource n M Closed StableIota Colimit C)

def stableBounded : BoundedIndDerived ℂ (enhancedSpace (TopCat.of M)).ambient :=
  ⟨(DerivedCategory.singleFunctor (IndSheaf ℂ (enhancedSpace (TopCat.of M)).ambient) 0).obj
    (stableIndCoefficient (TopCat.of M) Closed StableIota Colimit), S.stableBounded⟩

def localScalarCut (U : RelativelyCompactSubanalyticOpen n M)
    (K : EnhancedCategory ℂ (TopCat.of M) B P) : EnhancedCategory ℂ (TopCat.of M) B P :=
  (enhancedSourceProjection ℂ (TopCat.of M) B P).obj
    (((tensorFunctor ℂ (enhancedSpace (TopCat.of M)).ambient Tensor).obj
      ((inverseFunctor ℂ (baseProjection (TopCat.of M)) P).obj
        ⟨(DerivedCategory.singleFunctor (IndSheaf ℂ (TopCat.of M)) 0).obj (openProbe n M C U),
          S.probeBounded U⟩)).obj
            ((rightRepresentative ℂ (TopCat.of M) B P R).obj K))

variable
  [CompactSheafSource ℂ (doubleTimeSpace (TopCat.of M)).ambient]
  [CompactSheafSource ℂ (sumProduct (TopCat.of M))]
  (G : TimeSumGraphSource (TopCat.of M))
  (SumTensor : TensorSource ℂ (sumProduct (TopCat.of M)))
  (SumInverse : InverseSource ℂ (firstProjection (doubleTimeSpace (TopCat.of M))
    (enhancedSpace (TopCat.of M))))
  (SumProper : ProperSource ℂ (secondProjection (doubleTimeSpace (TopCat.of M))
    (enhancedSpace (TopCat.of M))))
  (TimeTensor : TensorSource ℂ (doubleTimeSpace (TopCat.of M)).ambient)
  (First : InverseSource ℂ (timeFirst (TopCat.of M)))
  (Second : InverseSource ℂ (timeSecond (TopCat.of M)))

/-- The condition that an enhanced ind-sheaf $K$ of $\mathbb{C}$-vector spaces on $M$ is
$\mathbb{R}$-constructible, for a Hausdorff space $M$ with charts in $\mathbb{C}^n$: for every
relatively compact subanalytic open subset $U$ of $M$ there is a bounded complex $F$ of sheaves on
$M \times \mathbb{R}$, whose extension by zero $Rj_! F$ to $M \times [-\infty, +\infty]$ is
$\mathbb{R}$-constructible (Definition 4.9.1 of the source), such that
$\pi^{-1} \mathbb{C}_U \otimes K$ is isomorphic, as an enhanced ind-sheaf, to the convolution in the
variable $t \in \mathbb{R}$ of the stable unit with $\iota(Rj_! F)$. Here $\pi$ is the projection to
$M$, and $\iota$ embeds sheaves on $M \times [-\infty, +\infty]$ in ind-sheaves by sending $G$ to
$\mathrm{Hom}(-, G)$. The stable unit is the colimit in ind-sheaves of the constant sheaves on the
closed sets $\{t \geq a\}$ of $M \times [-\infty, +\infty]$ as $a \to +\infty$. The conditions and
choices under which these operations are defined are taken as given. The source states the
definition for every subanalytic space $M$.

Source: [A. D'Agnolo and M. Kashiwara, *Riemann-Hilbert correspondence for holonomic D-modules*
(Definition 4.9.2)][dagnolo2015riemann]. -/
def IsEnhancedRConstructible (K : EnhancedCategory ℂ (TopCat.of M) B P) : Prop :=
  ∀ U : RelativelyCompactSubanalyticOpen n M,
    ∃ F : BorderedRealConstructibleModels.BorderedRConstructibleDerived M OrdinaryExtensionExact
        (TemperedDistributionSectionModels.ComplexCoordinates n),
      Nonempty (localScalarCut n M B P R Tensor Closed StableIota Colimit C S U K ≅
        (((convolutionBeforeQuotient ℂ (TopCat.of M) B P G SumTensor SumInverse SumProper
          TimeTensor First Second).obj (stableBounded n M Closed StableIota Colimit C S)).obj
            ((ordinaryBorderedRealization M OrdinaryExtensionExact OrdinaryExtensionBounded
              Iota IotaExact IotaBounded).obj F.obj)))

end MathlibExt.AlgebraicGeometry.EnhancedConstructibleIndModels
