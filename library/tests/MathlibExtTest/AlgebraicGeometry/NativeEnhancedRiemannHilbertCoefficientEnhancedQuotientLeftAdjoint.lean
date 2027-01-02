/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualCompactSheafSource
import MathlibExt.AlgebraicGeometry.NativeEnhancedRiemannHilbertCoefficientEnhancedQuotientLeftAdjoint

/-!
# Tests for the left adjoint of the enhanced quotient

The base is the complex line, so the enhanced space is the product of the plane with the extended
real line, and both parts of the null category occur: direct images from the two ends and inverse
images from the line. The abelian structures on ind-sheaves are the proved ones; the monoidal
structure and the two image functors stay hypotheses, as in the theorem. The tests build the functor
`L^E` from the theorem and derive its Hom bijection, the triangle identity which splits the quotient
of its counit, preservation of limits by the quotient, and uniqueness of maps from a value of `L^E`
to an object which the quotient sends to a terminal object. The last test takes a base of arbitrary
dimension.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry
namespace NativeEnhancedRiemannHilbertCoefficientEnhancedQuotientLeftAdjoint

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry
open CompactSupportIndSheaves NativeIndDifferentialContexts
open BorderedIndDerivedModels EnhancedIndQuotientModels EnhancedConvolutionModels
open BoundedIndOperationSources NativeEnhancedKernelFunctorModels NativeKernelReconstructionModels
open MathlibExt.CategoryTheory.NativeBoundedBimoduleModels
open WantedExt.AlgebraicGeometry.IndSheafSourceRequests
open WantedExt.AlgebraicGeometry.NativeEnhancedRiemannHilbertWanted

attribute [local instance] HasDerivedCategory.standard

/-- The complex line. -/
abbrev Line := TemperedDistributionSectionModels.ComplexCoordinates 1

local instance lineSource : CompactSheafSource ℂ (TopCat.of Line) :=
  actual_compact_sheaf_source ℂ _
local instance ambientSource : CompactSheafSource ℂ (enhancedSpace (TopCat.of Line)).ambient :=
  actual_compact_sheaf_source ℂ _
local instance boundarySource :
    CompactSheafSource ℂ (boundarySpace (enhancedSpace (TopCat.of Line))) :=
  actual_compact_sheaf_source ℂ _

-- The monoidal structure of ind-sheaves on this fixed space is a hypothesis of the theorem.
set_option linter.concreteInstances false

variable [IndSpaceSource (enhancedSpace (TopCat.of Line)).ambient]
  [(Bimod.forget (B := KY Line) (KY Line)).Additive]
  (E : ExactCoefficientSource (KY Line) (KY Line))
  (B : BoundedCoefficientSource (KY Line) (KY Line) E)
  (Boundary : ProperSource ℂ (boundaryInclusion (enhancedSpace (TopCat.of Line))))
  (Projection : InverseSource ℂ (baseProjection (TopCat.of Line)))

/-- The quotient functor over the line. -/
abbrev Q := coefficientEnhancedQ Line E B Boundary Projection

theorem line_isRightAdjoint : (Q E B Boundary Projection).IsRightAdjoint :=
  coefficient_enhanced_quotient_left_adjoint 1 Line E B Boundary Projection

/-- The functor `L^E` over the line, obtained from the theorem. -/
def LE : EnhancedCategory ℂ (TopCat.of Line) Boundary Projection ⥤
    BoundedModules (KY Line) (KY Line) :=
  have := line_isRightAdjoint E B Boundary Projection
  coefficientLeftRepresentative Line E B Boundary Projection

def adj : LE E B Boundary Projection ⊣ Q E B Boundary Projection :=
  have := line_isRightAdjoint E B Boundary Projection
  coefficientLeftAdjunction Line E B Boundary Projection

/-- Maps out of `L^E` are maps in the enhanced category. -/
example (F : EnhancedCategory ℂ (TopCat.of Line) Boundary Projection)
    (K : BoundedModules (KY Line) (KY Line)) :
    Nonempty (((LE E B Boundary Projection).obj F ⟶ K) ≃
      (F ⟶ (Q E B Boundary Projection).obj K)) :=
  ⟨(adj E B Boundary Projection).homEquiv F K⟩

/-- The image of the adjunction counit component at each bounded complex `K` in the enhanced
category is a split epimorphism. -/
example (K : BoundedModules (KY Line) (KY Line)) :
    IsSplitEpi ((Q E B Boundary Projection).map ((adj E B Boundary Projection).counit.app K)) :=
  ⟨⟨{
    section_ := (adj E B Boundary Projection).unit.app _
    id := (adj E B Boundary Projection).right_triangle_components K }⟩⟩

/-- The quotient functor preserves all limits which exist in the bounded derived category. -/
example {J : Type} [SmallCategory J] : PreservesLimitsOfShape J (Q E B Boundary Projection) := by
  have := line_isRightAdjoint E B Boundary Projection
  infer_instance

/-- An object killed by the quotient receives at most one map from any value of `L^E`. -/
example (F : EnhancedCategory ℂ (TopCat.of Line) Boundary Projection)
    (N : BoundedModules (KY Line) (KY Line))
    (hN : IsTerminal ((Q E B Boundary Projection).obj N))
    (f g : (LE E B Boundary Projection).obj F ⟶ N) : f = g :=
  ((adj E B Boundary Projection).homEquiv F N).injective (hN.hom_ext _ _)

/-- Complex affine space. -/
abbrev Aff (n : ℕ) := TemperedDistributionSectionModels.ComplexCoordinates n

/-- The theorem over affine space of arbitrary dimension. -/
example (n : ℕ) [CompactSheafSource ℂ (TopCat.of (Aff n))]
    [CompactSheafSource ℂ (enhancedSpace (TopCat.of (Aff n))).ambient]
    [IndSpaceSource (enhancedSpace (TopCat.of (Aff n))).ambient]
    [CompactSheafSource ℂ (boundarySpace (enhancedSpace (TopCat.of (Aff n))))]
    [(Bimod.forget (B := KY (Aff n)) (KY (Aff n))).Additive]
    (E : ExactCoefficientSource (KY (Aff n)) (KY (Aff n)))
    (B : BoundedCoefficientSource (KY (Aff n)) (KY (Aff n)) E)
    (Boundary : ProperSource ℂ (boundaryInclusion (enhancedSpace (TopCat.of (Aff n)))))
    (Projection : InverseSource ℂ (baseProjection (TopCat.of (Aff n)))) :
    (coefficientEnhancedQ (Aff n) E B Boundary Projection).IsRightAdjoint :=
  coefficient_enhanced_quotient_left_adjoint n (Aff n) E B Boundary Projection

end NativeEnhancedRiemannHilbertCoefficientEnhancedQuotientLeftAdjoint
end MathlibExtTest.AlgebraicGeometry
